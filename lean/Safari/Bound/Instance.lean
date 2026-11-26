import Safari.Bound.Linear
import SafariCompute.Context

/-!
# The Chansey encounter as an instance of the generic bound theory
-/

namespace Safari

open BigOperators Finset

/-- Shape of every continuation of `specTurn`. -/
theorem specTurn_cont {maxHP : Nat} {s : SafariState} {a : Act} {d : Draws} {o : Obs}
    {s' : SafariState} (h : specTurn chansey maxHP s a d = .cont o s') :
    (a = .ball ∧ o.act = .ball ∧
        (s', o.msg) = watchesCarefully chansey { s with balls := s.balls - 1 }) ∨
    (a = .bait ∧ o = ⟨.bait, none, (watchesCarefully chansey (throwBait s d.2.1.val)).2⟩ ∧
        s' = (watchesCarefully chansey (throwBait s d.2.1.val)).1) ∨
    (a = .rock ∧ o = ⟨.rock, none, (watchesCarefully chansey (throwRock s d.2.1.val)).2⟩ ∧
        s' = (watchesCarefully chansey (throwRock s d.2.1.val)).1) := by
  cases a <;> simp only [specTurn] at h
  · unfold ballTurn at h
    split_ifs at h <;> cases h
    left; exact ⟨rfl, rfl, rfl⟩
  · unfold baitTurn at h
    split_ifs at h <;> cases h
    right; left; exact ⟨rfl, rfl, rfl⟩
  · unfold rockTurn at h
    split_ifs at h <;> cases h
    right; right; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem roll_cases (r : Nat) : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by
  omega

/-- Continuations from a state of context `c` land in context `next c a o`. -/
theorem closed_spec (maxHP : Nat) : Closed (specTurn chansey maxHP) emb idx next := by
  intro c v a d o s' h
  obtain ⟨n, F, k⟩ := c
  rcases specTurn_cont h with ⟨rfl, ho, hs⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨act, sh, msg⟩ := o
    simp only at ho hs; subst ho
    cases k <;> fin_cases v <;>
      simp [emb, watchesCarefully, next, idx, chanseyF0] at hs ⊢ <;>
      obtain ⟨rfl, rfl⟩ := hs <;> simp
  · rcases roll_cases d.2.1.val with hr | hr | hr | hr | hr <;>
      cases k <;> fin_cases v <;>
      simp [emb, watchesCarefully, throwBait, next, idx, u8, hr] <;>
      (try split_ifs) <;> simp_all
  · rcases roll_cases d.2.1.val with hr | hr | hr | hr | hr <;>
      cases k <;> fin_cases v <;>
      simp [emb, watchesCarefully, throwRock, next, idx, u8, hr] <;>
      (try split_ifs) <;> simp_all
