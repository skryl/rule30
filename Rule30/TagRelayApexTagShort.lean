import Rule30.TagRelayApexTagShortGap

/-! An eleven-tick word on a single fixed column characterizes the empty tape. A match crossing between two return commands is impossible. -/
namespace Rule30.TagRelay.Apex.Tag.Short
open HiddenTile
open Holly.Home.Sixteen (Nibble Ready)
open Ruler (frame)
open Fir (view)
open Packet (Has evolve)
open ForwardLoom.Braid.Bell110Dock.Cert (fenced fence probe)
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000

variable {x : Row} {i : Nibble} {k t : Nat}

private theorem scheduled (g : With x i k) (l : t<14275) :
    found x t ↔ t=2107 ∧ i=5 := by
  constructor
  · intro h
    have atBit (r : Nat) (q : r<11) :
        Fixed.tone i (t+r)=(0x539:Nat).testBit r :=
      (earlyRead g (by omega)).symm.trans (h r q)
    have a : Fixed.signature (Fixed.tone i) (t+2)=true := by
      rw [Fixed.signature]
      simp only [Nat.add_assoc]
      rw [atBit 2 (by decide),atBit 3 (by decide),atBit 4 (by decide),
          atBit 5 (by decide),atBit 6 (by decide),atBit 7 (by decide),atBit 8 (by decide)]
      decide
    obtain ⟨p,q⟩ := (Fixed.unique _ _).mp a
    exact ⟨by omega,p⟩
  rintro ⟨rfl,rfl⟩
  intro j u
  rw [earlyRead g (by omega)]
  exact (by decide +kernel : ∀r : Fin 11,Fixed.tone 5 (2107+r.val)=(0x539:Nat).testBit r.val) ⟨j,u⟩

theorem during (g : Prepared x i) (k t : Nat) (l : t<visit) :
    found x (visit*k+t) ↔ t=2107 ∧ reaches i k=[] := by
  have a : With (run x (visit*k)) (position i k) k := ready g k
  have e : found x (visit*k+t) ↔ found (run x (visit*k)) t := by
    simp only [found,Nat.add_assoc,run_add]
  rw [e,←empty]
  by_cases h : t<14275
  · exact scheduled a h
  have b := ready g (k+1)
  rw [Nat.mul_succ,run_add,next] at b
  have u := exclude a b (by omega) l
  simp [u,show t≠2107 by omega]

theorem alarm (g : Prepared x i) (t : Nat) :
    found x t ↔ ∃n,t=visit*n+2107 ∧ reaches i n=[] := by
  constructor
  · intro h
    have v : 0<visit := by decide
    rw [←Nat.div_add_mod t visit,during g _ _ (Nat.mod_lt _ v)] at h
    refine ⟨t/visit,?_,h.2⟩
    rw [←h.1,Nat.div_add_mod]
  rintro ⟨n,rfl,u⟩
  exact (during g n 2107 (by decide)).mpr ⟨rfl,u⟩

theorem physical : ∃e : Encoding,∀i,Prepared (e.row (tape i)) i ∧
    ∀t,found (e.row (tape i)) t ↔ ∃n,t=visit*n+2107 ∧ reaches i n=[] := by
  obtain ⟨e,h⟩ := encoding
  exact ⟨e,fun i => ⟨h i,alarm (h i)⟩⟩

end Rule30.TagRelay.Apex.Tag.Short
