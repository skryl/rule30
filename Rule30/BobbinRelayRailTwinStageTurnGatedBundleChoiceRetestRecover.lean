import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestShared

/-!
The destructive retest re-establishes the two-register invariant. Both
trains restart at count zero. The fresh marker controls every rear gain.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

variable {x s : Tape} {n i j B m k r d : Nat} {a b : Bool}

theorem fresh (h : At x n (Flip.line b j)) (t : drop x n=Flip.Reset.stock s) :
    Retained (passes x 4) (n+104) 0 0 (j==0) ∧ drop (passes x 4) (n+104)=s := by
  obtain ⟨p,q⟩ := Flip.Reset.transmit h t
  have f := Flip.crossZero (Dispatch.fromSignal p q (j==0))
  have e : replace (passes x 3) (n+6+13) (j==0)=passes x 3 := by
    funext i
    rw [replace]
    split
    · subst i
      exact (Flip.Reset.contact h t).symm
    rfl
  rw [e] at f
  have u : state (passes x 3) (n+104)=cold := (Flip.head f.1).1
  have g : push (passes x 4)=passes x 3 := RingScan.invert _
  obtain ⟨z,y⟩ := Flip.Reset.restart h t
  exact ⟨⟨⟨rfl,by rw [show steps (passes x 4) (15*0)=passes x 4 by rfl,g,u]⟩,z⟩,y⟩

private def prefixBits : Nat := 0x1df
private def middle := digits "020"
private def rest := Twin.FrontSelect.route.drop 2

private theorem enter (hn : 2≤n) (h : Retained x n 0 0 b) (w : Window x n 1687 Twin.selector) :
    Double.LongFront x (n+12) Double.firstClock 7 middle := by
  have p : Window x n 12 prefixBits.testBit := by
    have a : ∀i : Fin 12,Twin.selector i.val=prefixBits.testBit i.val := by decide +kernel
    intro i hi
    exact (w i (by omega)).trans (a ⟨i,hi⟩)
  have t : trace x n 4=endMark.take 4 :=
    (At.take (a:=endMark.take 4) (b:=(Flip.mark b).drop 4) h.rear).1
  have z : Future x n [cold] := future_cons.mpr ⟨h.front.2,rfl⟩
  have c : Future x (n+12) ((past Double.firstClock 7).reverse++middle) :=
    examine_ok (l:=10) hn p t z (by decide +kernel)
  have d : trace (steps x 0) (n+12) 0=past Double.firstClock 0 := rfl
  have u : past Double.firstClock 7++part Double.firstClock 0=
      past Double.firstClock (0%15+7) := rfl
  have r := splice (k:=7) (by rfl) d u c
  exact ⟨rfl,by decide,r.1,r.2⟩

private theorem suffix :
    Forward.inspect pulse [cold] rest (Twin.selectorBits >>> 12) 7 Double.firstClock middle=true := by
  have q := Twin.FrontSelect.checked
  change Forward.inspect pulse [cold]
    (⟨1,2,digits "021221200212002",digits "2"⟩::
     ⟨7,5,Double.firstClock,middle⟩::rest)
    Twin.selectorBits 0 pulse [cold]=true at q
  rw [Forward.inspect,Bool.and_eq_true,Forward.inspect,Bool.and_eq_true] at q
  exact q.2.2

theorem first (hn : 2≤n) (h : Retained x n 0 0 b) (w : Window x n 1687 Twin.selector) :
    Retained x (n+1687) 76 (11+b.toNat) b := by
  have u : Window x (n+12) (Forward.length rest) (Twin.selectorBits >>> 12).testBit := by
    have l : Forward.length rest=1675 := rfl
    intro i hi
    rw [Nat.add_assoc,w _ (by omega),Twin.selector,Nat.testBit_shiftRight]
  have t := Double.LongFront.advance (n:=n+12) (k:=0) (by omega) suffix (enter hn h w) u
  rw [show Forward.length rest=1675 by rfl,show Forward.gain rest=1133 by rfl,
    show n+12+1675=n+1687 by omega,show 15*0+7+1133=15*76 by rfl] at t
  refine ⟨?_,Choice.chosen h.rear w⟩
  exact ⟨t.train,(future_cons.mp t.mark).1⟩

theorem sequence (hn : 2≤n) (h : Retained x n 0 0 b) (d : drop x n=copies k s) :
    Retained x (n+1687*k) (76*k) ((11+b.toNat)*k) b ∧ drop x (n+1687*k)=s := by
  cases k with
  | zero => exact ⟨h,d⟩
  | succ k =>
    rw [copies,Stage.copies] at d
    obtain ⟨w,q⟩ := Stage.unpack d
    have y := travel (k:=k) (by omega) (by omega) (first hn h w) q
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      show n+(1687*k+1687)=n+1687+1687*k by omega,
      Nat.add_comm (76*k),Nat.add_comm ((11+b.toNat)*k)]
    exact y

theorem recover (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (k : Nat) :
    Retained (output x m) (cut n m+104+1687*k) (76*k) (11*k+gain j m k) (flag j m) ∧
      drop (output x m) (cut n m+104+1687*k)=material := by
  obtain ⟨h,d⟩ := ready p l v
  obtain ⟨z,t⟩ := fresh h.rear d
  have u : drop (passes (input x m) 4) (cut n m+104)=copies k material := by
    rw [copies,material,Stage.fixed];exact t
  have e := sequence (by omega) z u
  rw [Nat.add_mul] at e
  rw [output,passes_add]
  exact e

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
