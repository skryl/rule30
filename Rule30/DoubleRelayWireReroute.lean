import Rule30.DoubleRelayWireEdit

/-!
Reversing the sign at any positive X record leaves the next X intact,
changes Y, changes every later X dispatch, and reverses the all-time
verdict of the same two-sample receiver.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Recurrent

structure Fork (m a p : Nat) (z w : Row) (b : Bool) : Prop where
  usual : At m z (bank a 1 p) b
  edited : At m w (bank a 1 p) (!b)

variable {m a n p i : Nat} {q : Bool} {x z w : Row}

theorem Fork.read (f : Fork m a p z w q) :
    Wire.read m z 0=begin a q.toNat ∧ Wire.read m w 0=begin a (!q).toNat ∧
    testY z (site m (bank a 1 p).length)=(!q) ∧ testY w (site m (bank a 1 p).length)=q := by
  have pos : 0<(bank a 1 p).length := by rw [bankLength];omega
  rw [f.usual.read pos,f.edited.read pos,readBank,readBank,f.usual.zeroY,f.edited.zeroY,
    register,register]
  cases q <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Fork.later (f : Fork m a p z w q) (l : i≤a) :
    let b := Layout.flip q (1+i)
    let s := site m (bank (a-i) 0 p).length
    run z (tick 1 i) s=b ∧ run w (tick 1 i) s=(!b) ∧
      Wire.read m (run z (tick 1 i)) 0=live (a-i) b 0 ∧
      Wire.read m (run w (tick 1 i)) 0=live (a-i) (!b) 0 ∧
      Wire.read m (run z (write 1 i)) 0=written (a-i) b ∧
      Wire.read m (run w (write 1 i)) 0=written (a-i) (!b) := by
  have u := f.usual.visit l
  have e := f.edited.visit l
  rw [flipNot] at e
  have r := u.enter
  have t := e.enter
  have k : 0<(bank (a-i) 0 p).length := by rw [bankLength];omega
  have y : 0<(tail (a-i) p).length := by rw [tailLength];omega
  simp only [write,run_add,u.bit,e.bit,u.read k,e.read k,r.read y,t.read y,readBank,readTail,
    and_self]

def cut (m a n i p : Nat) (x : Row) :=
  toggle (run x (write n i+11)) (port m a i p-7)

theorem At.reroute (h : At m x (bank a n p) q) (l : i<a) :
    let b := Layout.flip q (n+i)
    let u := write n i+11
    let j := port m a i p-7
    run x u j=b ∧ cut m a n i p x j=(!b) ∧
      Fork m (a-i-1) p (run x (write n i+13)) (run (cut m a n i p x) 2) b ∧
      Window.History x u j (!flow (bank a n p) q) (time m (bank a n p).length) := by
  have u := h.record (Nat.le_of_lt l)
  let k := a-i-1
  have v : a-i=k+1 := by unfold k;omega
  have c : port m a i p=site m (0::bank k 1 p).length := by rw [port,v,Wire.next]
  rw [v,Wire.next] at u
  have e : cut m a n i p x=changed m (0::bank k 1 p) (run x (write n i)) := by
    rw [cut,changed,c,run_add]
  have s := h.feedback l
  have b : cut m a n i p x (port m a i p-7)=(!Layout.flip q (n+i)) := by
    rw [cut,Recurrent.toggle,if_pos rfl,s.1]
  refine ⟨s.1,b,?_,?_⟩
  · rw [e,run_add]
    exact ⟨u.copy,by rw [←Wire.copy (Layout.flip q (n+i))];exact u.force⟩
  apply Window.splice h.report (by unfold time write tick;rw [bankLength];omega)
    (by rw [c,site,Window.center];have := Window.pinLarge (horizon m);omega)
  have z := u.forcedReport
  rw [Wire.copy,runBank,flipNot,←flipAdd,show n+i+(1+k)=n+a by omega] at z
  have r : time m (bank a n p).length-(write n i+11)=
       2+13*(bank k 1 p).length+Window.lag (horizon m) := by
    unfold time write tick;rw [bankLength,bankLength];omega
  rw [r,runBank]
  rw [←e] at z
  exact z

end Rule30.Two.Feedback.Five.Watch.Wire
