import Rule30.ForwardLoomSeamRead

/-! One ordinary orbit under the row decoder. Each completed free
frame performs two or four actual cyclic commands. At each reached
frame the source test agrees with both fixed physical alarms. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

theorem Path.halts {s z : State} {d : Nat} (a : Path s d z) :
    Halts CTS.next marked s ↔ Halts CTS.next marked z := by
  constructor
  · rintro ⟨t,f⟩
    have g : d≤t := Nat.le_of_not_lt fun l => a.clear _ l f
    refine ⟨t-d,?_⟩
    change marked (after z _)
    rw [←a.same,←combine,Nat.add_sub_of_le g]
    exact f
  rintro ⟨t,f⟩
  refine ⟨d+t,?_⟩
  change marked (after s _)
  rw [combine,a.same];exact f

theorem Clocked.renew {x y : Row} {a : Nat} (h : Clocked x)
    (g : Gap x (2*a) y) : broken x ↔ broken y := by
  have f (j : Nat) : beat y j=beat x (a+j) := by
    rw [beat,beat,←g.eq,←run_add,show 2*a+(2*j+1)=2*(a+j)+1 by omega]
  constructor
  · rintro ⟨j,m⟩
    have l : a≤j := by
      apply Nat.le_of_not_lt;intro r
      exact g.silent (2*j) (by omega) ((h.pulse j fun i e => g.silent _ (by omega)).mp m)
    exact ⟨j-a,by rw [f,Nat.add_sub_of_le l,m]⟩
  rintro ⟨j,m⟩
  exact ⟨a+j,(f j).symm.trans m⟩

variable {u : Word} {q : Bool} {n m : Nat} (h : Prefix u q n)
include h

theorem Prefix.agreement (v : Word) (l : (u++v).length≤m) :
    let x := frameAt u v
    (Halts CTS.next marked (read x m) ↔ alarm.eventually x) ∧
      (Halts CTS.next marked (read x m) ↔ broken x) := by
  obtain ⟨r,_,f⟩ := h.station
  have d : Gap (seed (u++v)) (20*u.length) (frameAt u v) := ⟨rfl,(f v).silent⟩
  dsimp only
  rw [h.recovered _ l,←(h.path v).halts]
  refine ⟨?_,?_⟩
  · rw [physical,installed,d.eventual]
  rw [(oscillator _).1,installed]
  rw [show 20*u.length=2*(10*u.length) by omega] at d
  exact (stationary _).renew d

theorem Prefix.transit {b : Bool} (v : Word) (l : (u++b::v).length≤m)
    (e : hit q b=false) :
    let x := frameAt u (b::v)
    Gap x 20 (run x 20) ∧ Path (read x m) (cost b) (read (run x 20) m) ∧
      past (run x 20) m=u++[b] := by
  have a := Prefix.snoc (b:=b) h e
  have z : u++b::v=(u++[b])++v := by simp
  have t : 20*(u++[b]).length=20*u.length+20 := by simp [Nat.mul_succ]
  have k : run (frameAt u (b::v)) 20=frameAt (u++[b]) v := by
    rw [frameAt,frameAt,seen,seen,z,t,run_add]
  have d : ((u++[b])++v).length≤m := z ▸ l
  dsimp only
  rw [k,h.recovered _ l,a.recovered _ d]
  refine ⟨⟨k,?_⟩,transition q b v n e,a.saved _ (by simp at d ⊢;omega)⟩
  intro j r
  obtain ⟨_,_,f⟩ := a.station
  rw [frameAt,seen,z,←run_add]
  exact (f v).silent _ (by omega)

end Rule30.ForwardLoom.Seam
