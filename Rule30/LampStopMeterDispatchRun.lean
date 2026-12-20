import Rule30.LampStopMeterDispatchBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000

/-!
Start at the nearest simultaneous high. The selected live register
passes through its own instruction, then every prior switch and
instruction, in the physical order from east to west.
-/

namespace Field.Machine.Finite.Beacon.Dispatch
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {L n m i k d : Nat} {p q : Bits} {f : Program L} {g : Switches} {c : Bool}

def route (f : Program L) (p q : Bits) : Nat → List Bool
  | 0 => []
  | k+1 => path (p k) (q k) ++ ((f k).word ++ route f p q k)

def trail (f : Program L) (p q : Bits) (k : Nat) := (f k).word ++ route f p q k

def compose (s t : Registers) := Registers.mk t.data (s.pulses+t.pulses)

def follow (f : Program L) : Nat → Bool → Registers
  | 0,c => ⟨c,0⟩
  | k+1,c =>
    let a := (f k).act c
    let b := follow f k a.data
    ⟨b.data,8+(a.pulses+b.pulses)⟩

def onward (f : Program L) (k : Nat) (c : Bool) :=
  let a := (f k).act c
  compose a (follow f k a.data)

def answerAt (f : Program L) (k : Nat) (i : Nat) (c : Bool) :=
  let a := onward f k c
  Registers.mk a.data (i+a.pulses)

def Emits (w i : Nat) (c : Bool) :=
  ∀ {x : Tape} {n : Nat}, Window x (n+2) 152 w.testBit → Running x (n+2+152) i c

def Quiet (p q : Bits) (g : Switches) (k : Nat) :=
  ∀j<k, g j=tile (p j) (q j) ∧ (p j && q j)=false

theorem length (f : Program L) (p q : Bits) (k : Nat) : width (route f p q k)=(152+L)*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [route,count,count,extent,Job.span,ih,Nat.mul_succ];omega

theorem routes (f : Program L) (p q : Bits) (k : Nat) (c : Bool) :
    Works (register c) (register (follow f k c).data) (route f p q k) (follow f k c).pulses := by
  induction k generalizing c with
  | zero => exact Tap.identity c
  | succ k ih =>
    exact Works.follow (relay _ _ c) (Works.follow ((f k).sound c) (ih _))

theorem consume (f : Program L) (p q : Bits) (k : Nat) (c : Bool) :
    Works (register c) (register (onward f k c).data) (trail f p q k) (onward f k c).pulses :=
  Works.follow ((f k).sound c) (routes f p q k _)

theorem dormant (a : Quiet p q g k) (e : n+edge L k=d) :
    drop (line (place f g) d) n=prefixTape (route f p q k) Ripple.tail := by
  induction k generalizing n with
  | zero =>
    funext j
    rw [drop,line,place,if_pos (by unfold edge at e;omega),wallpaper,
      show (-((↑d:Int)-↑(n+j:Nat))%20).toNat=j%20 by unfold edge at e;omega]
    have u : ∀r : Fin 20,picture r 0=(Ripple.code true false).testBit r := by decide +kernel
    exact u ⟨j%20,by omega⟩
  | succ k ih =>
    have z := a k (by omega)
    have s := segment (f:=f) (g:=g) e
    rw [z.1] at s
    rw [next] at e
    rw [route,pack,pack,packet z.2 s,instruction (k:=k) (by omega),
      ih (fun j l => a j (by omega)) (by omega)]

theorem active (a : Quiet p q g k) (e : Emits (g k) i c) (limit : Nat) :
    let r := answerAt f k i c
    ∃n : Nat,limit≤n ∧ 2≤n ∧
      Running (line (place f g) (n+20)) n r.pulses r.data := by
  let N := limit+2+(152+L)*(k+1)
  have z : limit+2+edge L (k+1)=N+20 := by unfold edge N;omega
  have h := e (segment (f:=f) (g:=g) z)
  rw [next] at z
  have b : drop (line (place f g) (N+20)) (limit+2+152)=
      prefixTape (trail f p q k) Ripple.tail := by
    rw [trail,pack,instruction (k:=k) (by omega),dormant a (by omega)]
  have t := transfer (consume f p q k c) (by omega) h b Ripple.stable
  rw [trail,count,Job.span,length,
      show limit+2+152+(L+(152+L)*k)=N by unfold N;rw [Nat.mul_succ];omega] at t
  exact ⟨N,by unfold N;omega,by unfold N;omega,t⟩

theorem output (f : Program L) (a : Quiet p q g k) (e : Emits (g k) i c) :
    let r := answerAt f k i c
    First (place f g) (due 5 r.pulses r.data-7) r.data :=
  recognize (fun _ l => if_pos l) (active a e)

def Selected (p q : Bits) (k : Nat) :=
  p k=true ∧ q k=true ∧ ∀j<k,(p j && q j)=false

theorem start (h : Selected p q k) : Emits (labels p q k) 4 true := by
  rw [labels,h.1,h.2.1]
  exact fun w => activate w

theorem selected (h : Selected p q k) : Quiet p q (labels p q) k :=
  fun j l => ⟨rfl,h.2.2 j l⟩

theorem report (f : Program L) (h : Selected p q k) :
    let r := answerAt f k 4 true
    First (board f p q) (due 5 r.pulses r.data-7) r.data :=
  output f (selected h) (start h)

end Field.Machine.Finite.Beacon.Dispatch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
