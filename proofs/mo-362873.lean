import OMAStatements.S_mo_362873

-- Credit: @kellykeegan575-code
-- Reduce the cubic modulo nine, then construct witnesses from the two quotients.
theorem OMA.solution : type_of% @OMA.S_mo_362873.main := by
  intro n
  constructor
  · rintro ⟨a,b,c,rfl⟩
    have h : ∀ x y z : ZMod 9, let t := x^3+y^3+z^3-3*x*y*z;
                               t ≠ 3 ∧ t ≠ 6 := by decide +kernel
    have e := ZMod.intCast_mod (a^3+b^3+c^3-3*a*b*c) 9
    push_cast at e
    have t := h a b c
    constructor <;> intro k <;> rw [k] at e <;> norm_num at e <;> grind
  · intro h
    let k := n / 3
    let j := n / 9
    by_cases p : n % 3 = 1
    · exact ⟨k,k,k+1,by ring_nf; omega⟩
    by_cases q : n % 3 = 2
    · exact ⟨k,k+1,k+1,by ring_nf; omega⟩
    exact ⟨j-1,j,j+1,by ring_nf; omega⟩
