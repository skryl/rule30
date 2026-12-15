import Rule30.HiddenTileAcornRead

/-! Literal data slots. The first layout tests the register and one
sample. The second writes two successive samples independently. -/
namespace Rule30.HiddenTile.Acorn

def gate (e d : Bool) := 0x100c + 2*e.toNat + 2048*d.toNat

theorem gateCheck : ∀ e d : Bool,
    inside 0 ((gate e d).testBit 1) (gate e d%1024)=true ∧
    (gate e d).testBit 1=e ∧ (gate e d).testBit 11=d ∧ (walk (gate e d) 20).testBit 3=d := by
  decide +kernel

theorem gateReads {x : Row} (a : West x 0) {e d : Bool} (h : Reads x 24 (gate e d)) :
    Armed x ∧ x 1=e ∧ x 11=d ∧ datum x 0=d ∧ reg x 1=update e d ∧
      (detector.fires (run x 20) ↔ e=false ∧ d=false) := by
  obtain ⟨v,u,r,c⟩ := gateCheck e d
  have b := h.ready (by decide) a v
  have i : reg x 0=e := (h 1 (by decide)).trans u
  have j : datum x 0=d := (h.after b (t:=20) (by decide) 3 (by decide)).trans c
  have z := b.write 0
  have w := b.report 0
  rw [i,j] at z w
  exact ⟨b,i,(h 11 (by decide)).trans r,j,z,w⟩

def two (u v : Bool) := 0x2b283a60458e ^^^ (u.toNat<<<14) ^^^ (v.toNat<<<24)

set_option maxRecDepth 4000 in
theorem twoCheck : ∀ u v : Bool, let z := two u v
    inside 0 (z.testBit 1) (z%1024)=true ∧ z.testBit 1=true ∧
    z.testBit 14=(!u) ∧ z.testBit 24=v ∧
    (walk z 20).testBit 3=u ∧ (walk z 42).testBit 3=v := by
  decide +kernel

variable {x : Row} {u v : Bool}

theorem successive (a : West x 0) (h : Reads x 46 (two u v)) :
    Armed x ∧ x 1=true ∧ x 14=(!u) ∧ x 24=v ∧ datum x 0=u ∧ datum x 1=v := by
  obtain ⟨g,b,l,r,d,f⟩ := twoCheck u v
  have s := h.ready (by decide) a g
  exact ⟨s,(h 1 (by decide)).trans b,(h 14 (by decide)).trans l,(h 24 (by decide)).trans r,
    (h.after s (t:=20) (by decide) 3 (by decide)).trans d,
    (h.after s (t:=42) (by decide) 3 (by decide)).trans f⟩

theorem coincidence (a : West x 0) (h : Reads x 46 (two u v)) :
    reg x 1=u ∧ (detector.fires (run x 42) ↔ u=false ∧ v=false) ∧
      ∀ t<42, ¬detector.fires (run x t) := by
  obtain ⟨s,i,_,_,d,f⟩ := successive a h
  have q : reg x 1=u := by
    have p := s.write 0
    rw [show reg x 0=true from i,d,update] at p
    simpa using p
  have r := s.report 1
  rw [q,f] at r
  refine ⟨q,r,?_⟩
  intro t l z
  obtain ⟨n,m,_⟩ := s.previous i z
  omega

theorem vetoCheck :
    let z := walk (two false false) 22 ^^^ 2
    inside 0 (z.testBit 1) (z%1024)=true ∧ z.testBit 1=true ∧ (walk z 20).testBit 3=true := by
  decide +kernel

theorem veto (a : West x 0) (h : Reads x 46 (two false false)) :
    let y := toggle (run x 22) 1
    Armed y ∧ y 1=true ∧ datum y 0=true ∧ ∀ t≤20, ¬detector.fires (run y t) := by
  obtain ⟨s,_⟩ := successive a h
  have b := (h.after s (t:=22) (by decide)).change 1
  have c : West (toggle (run x 22) 1) 0 := (s.wall 22).change 1
  have v := b.ready (by decide) c vetoCheck.1
  have e := (b 1 (by decide)).trans vetoCheck.2.1
  refine ⟨v,e,(b.after v (t:=20) (by decide) 3 (by decide)).trans vetoCheck.2.2,?_⟩
  intro t l z
  obtain ⟨_,m,_⟩ := v.previous e z
  omega

end Rule30.HiddenTile.Acorn
