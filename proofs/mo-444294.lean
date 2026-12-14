import OMAStatements.S_mo_444294

-- Credit: @kellykeegan575-code
open OMA.S_mo_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  have sub {x y : NPair G} (r : rel x y) (s : rel y x) : x.H ≤ y.H := by
    intro h hh
    obtain ⟨n,hn,b,hb,rfl⟩ := r.2 h hh
    exact y.H.mul_mem (y.le (s.1 hn)) hb
  refine { refl := fun x => ⟨le_rfl, fun h hh =>
    ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩, trans := ?_, antisymm := ?_ }
  · intro x y z r s
    refine ⟨s.1.trans r.1, fun h hh => ?_⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := r.2 h hh
    obtain ⟨c,hc,d,hd,rfl⟩ := s.2 b hb
    exact ⟨a*c, x.N.mul_mem ha (r.1 hc), d, hd, (mul_assoc ..).symm⟩
  · intro x y r s
    have := le_antisymm (sub r s) (sub s r)
    have := le_antisymm r.1 s.1
    cases x; cases y; grind
