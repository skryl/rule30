import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayScan

/-!
Exclude false reports on the whole trajectory before the first command.
Every certificate uses one record and the common latch of the next,
so no restriction is imposed on later data bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Monitor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d : Bool}

def bytes (d : Bool) : Nat :=
  if d then 0xf8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28f8bc62ea3e2ea3e2f18ba8f8a3e2f18ba8f8a3e28f8bc62ea3e28f8a3e28f8bc62ea3e2ea3e2ea3e2f18ba8f8ba8f8bc62ea3e2ea3e28f8bc62ea3e2f18ba8f8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28
  else 0xf8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28f8bc62ea3e2ea3e2f18ba8f8a3e2f18ba8f8a3e28f8bc62ea3e28f8a3e28f8bc62ea3e2ea3e2ea3e2f18ba8f8ba8f8bc62ea3e2ea3e28f8ba8f8a3e2f18ba8f8bc62ea3e2ea3e2f18bc62ea3e2f18ba8f8a3e28f8a3e28f8a3e2ea3e28

def idle (d : Bool) :=
  scan 984 (bytes d) 216 (Horizon.encode (stack 18).reverse) 143 744

def edge (d : Bool) :=
  scan 984 (bytes d) 216 (Horizon.encode (stack 18).reverse) (143+216) 528

def partialScan (d : Bool) (r : Fin 31) :=
  scan 984 (bytes d) 144 (Horizon.encode (stack 12).reverse) (143+24*r.val) 24

def live (b d : Bool) :=
  scan 984 (bytes d) (prolonged (!b)).length (Horizon.encode (prolonged (!b))) 143 287

private theorem clear : ∀d,idle d=true := by decide +kernel
private theorem shifted : ∀d,edge d=true := by decide +kernel
private theorem initialChecks : ∀d r,partialScan d r=true := by decide +kernel
private theorem active : ∀b d,live b d=true := by decide +kernel

private theorem captured : ∀d,∀j : Fin 984,
    tape (field d++latch) Switch.zero j.val=(bytes d).testBit j.val := by decide +kernel

theorem window (h : drop x n=stream a i) :
    Window x n 984 (bytes (a i)).testBit := by
  rw [advance a i,supply a (i+1),←tape_append] at h
  intro j l
  exact (congrFun h j).trans ((Prime.early _ _ Switch.zero j (by
    rw [span_append,span_field];exact l)).trans (captured (a i) ⟨j,l⟩))

theorem quiet (h : Waiting x n k b a i) (l : 18≤k) (e : t<744) :
    ¬ Event (steps x t) (n+143+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have f := (Horizon.exact_word _).mpr h.pulses.split.1.future
  exact checked (window h.data) f (clear (a i)) e

/-- The initial incomplete pass. With one possible offset handled
separately, whole pairs of pulses reduce this to a 24-tick scan. -/
theorem fragment (h : Waiting x n k b a i) (l : 36≤k) (e : 24*r+t<744)
    (g : r=9 ∨ 18≤r ∨ 80≤k) : ¬ Event (steps x t) (n+(143+24*r)+t) := by
  by_cases q : r=9
  · subst r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 18≤k by omega)
    have f := (Horizon.exact_word _).mpr h.pulses.split.1.future
    exact checked (window h.data) f (shifted (a i)) (by omega : t<528)
  let u := t/24
  let v := t%24
  have y : t=24*u+v := by unfold u v;omega
  have z : v<24 := by unfold v;omega
  rw [show k=2*u+(12+(k-2*u-12)) by omega] at h
  have w := h.consume
  have f := (Horizon.exact_word _).mpr w.pulses.split.1.future
  rw [show n+(143+24*r)+t=n+(143+24*(r+u))+v by omega,
    show t=12*(2*u)+v by omega,steps_add]
  exact checked (window w.data) f (initialChecks (a i) ⟨r+u,by omega⟩) z

theorem imminent (h : Ready x n b a i) (r : t<287) :
    ¬ Event (steps x t) (n+143+t) := by
  have f := (Horizon.exact_word _).mpr h.live.future
  exact checked (window h.data) f (active b (a i)) r

/-- At every monitor, the final pass starts at the marker and all
earlier full or partial passes start with at least eighteen pulses. -/
theorem before (hn : 2≤n) (h : Waiting x n k false a 0) (c : k%18=0) (hk : 36≤k)
    (g : t<744*(k/18)+528*l+287) : ¬ Event (steps x t) (n+143+t+216*l) := by
  let j := (t+216*l)/744
  let r := (t+216*l)%744
  have e : 744*j+r=t+216*l := by unfold j r;omega
  have m : r<744 := by unfold r;omega
  have f := Waiting.many hn h j
  by_cases p : r≤t
  · let u := (t-r)/12
    have y : t=12*u+r := by unfold u;omega
    rw [show k+44*j=u+18*(k/18+l-j) by omega] at f
    have w := f.consume
    rw [show n+143+t+216*l=n+744*j+143+r by omega,y,steps_add]
    by_cases q : j<k/18+l
    · exact quiet w (by omega) (by omega)
    rw [show k/18+l-j=0 by omega] at w
    exact imminent w.ready (by omega)
  let u := (r-t)/24
  have y : r=24*u+t := by unfold u;omega
  rw [show n+143+t+216*l=n+744*j+(143+24*u)+t by omega]
  exact fragment f (by omega) (by omega) (by
    by_cases a : j=0
    · have f : u=9*l := by omega
      omega
    omega)

private def line (b d : Bool) :=
  (stack (11+(enabled b d).toNat)).reverse++fork b d
private def initial := ((stack 10).reverse.take 119).reverse

private theorem extract : ∀b d,
    line b d=initial.reverse ++ (packet b d++(line b d).drop (119+(packet b d).length)) := by
  decide +kernel

private theorem keep {p q : Trace} (h : Future x n (p++q)) : Future x n p := by
  induction p generalizing x with
  | nil => rfl
  | cons r p ih =>
    rw [List.cons_append,future_cons] at h
    exact future_cons.mpr ⟨h.1,ih h.2⟩

theorem packetAt (hn : 2≤n) (g : Loaded x n b a i s) :
    Future (steps x 119) (n+190) (packet b (a i)) := by
  have p := g.data
  rw [gate,tape_append] at p
  obtain ⟨f,l⟩ := (signal b (a i)).issue hn g.live p
  have w : Future x (n+190) (line b (a i)) := by
    apply f.future.join
    rw [List.length_reverse,stack,train_size]
    exact l.future
  rw [extract] at w
  exact keep (Live.split w).2

theorem respond (hn : 2≤n) (h : Ready x n b a i) :
    Future (steps x 287) (n+430) (packet b (a i)) := by
  have e := packetAt (by omega) (Ready.load hn h)
  rw [←steps_add] at e
  exact e

end Field.Pair.Prime.SixPulse.Command.Monitor

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
