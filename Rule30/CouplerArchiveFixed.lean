import Rule30.CouplerArchiveFirst

/-! A common physical receiving site and both exterior phases can
be held fixed as the transmitter moves arbitrarily far east. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def send (n : Nat) (a b c : Bool) := view (Triple.start a b c) (-26*↑n)
def hit (x : Row) (t : Nat) (a b c : Bool) := Trace (run x t) (-61) (pulse a b c)

theorem pins (n : Nat) (a b c : Bool) :
    let x := send n a b c
    x (26*↑n+26)=a ∧ x (26*↑n+29)=b ∧ x (26*↑n+32)=c ∧
    ∀i : Int,26*(n:Int)+50≤i → x i=false := by
  have h := Triple.literal (Drive.field Triple.loop) a b c
  simp only [send,view,show -26*(n:Int)+(26*↑n+26)=26 by omega,
    show -26*(n:Int)+(26*↑n+29)=29 by omega,show -26*(n:Int)+(26*↑n+32)=32 by omega]
  exact ⟨h.1,h.2.1,h.2.2,fun i l=>Triple.blank (Drive.field Triple.loop) a b c _ (by omega)⟩

theorem exterior : ∃s p : Nat,0<p ∧ s+p≤2^52 ∧
    (∀i,i≤(-40:Int)-s → send 0 false false false (i-p)=send 0 false false false i) ∧
    ∀n a b c i,i≤(-40:Int)-s → send (p*n) a b c i=send 0 false false false i := by
  obtain ⟨s,p,l,u,w⟩ := Triple.periodic
  have multiple (n : Nat) (a b c : Bool) (i : Int) (g : i≤(-40:Int)-s) :
      Triple.start a b c (i-↑(p*n))=Triple.start a b c i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Int.natCast_add,←Int.sub_sub,w _ _ _ _ (by omega),ih]
  refine ⟨s,p,l,u,fun i g=>?_,fun n a b c i g=>?_⟩
  · simpa [send,view] using w false false false i g
  rw [send,send,view,view,show -26*↑(0:Nat)+i=i by omega,
    show -26*↑(p*n:Nat)+i=i-↑(p*(n*26):Nat) by rw [←Nat.mul_assoc,Int.natCast_mul (p*n)];omega,
    multiple _ _ _ _ _ g]
  have a₁ := (literal a b c).1 i (by omega)
  have a₂ := (literal false false false).1 i (by omega)
  exact a₁.trans a₂.symm

theorem shift {d e f : Bool} :
    hit (send n a b c) t d e f ↔ Seen (Triple.start a b c) (5+2*n) t d e f := by
  have q (r : Nat) : run (run (send n a b c) t) r (-61)=
      run (run (Triple.start a b c) t) r (port (5+2*n)) := by
    rw [send,view_run,view_run,view,show -26*↑n+(-61)=port (5+2*n) by unfold port position;omega]
  simp only [hit,Seen,Trace,q]

theorem receive (n : Nat) (a b c : Bool) :
    let y := send n a b c
    hit y (130+52*n) a b c ∧
    (∀t d e f,hit y t d e f → 130+52*n≤t) ∧
    (∀d e f,hit y (130+52*n) d e f → (a,b,c)=(d,e,f)) ∧
    run y (197+52*n) (-61)=(!(a || b || c)) := by
  have h := first (literal a b c) n
  dsimp only at h
  rw [show 26*(5+2*n)=130+52*n by omega] at h
  refine ⟨shift.mpr h.1,fun t d e f z=>h.2.1 t d e f (shift.mp z),
    fun d e f z=>h.2.2.1 d e f (shift.mp z),?_⟩
  rw [send,view_run,view,show -26*↑n+(-61)=port (5+2*n) by unfold port position;omega,
    show 197+52*n=130+52*n+67 by omega]
  exact h.2.2.2

end Rule30.Coupler.Archive.Pickup
