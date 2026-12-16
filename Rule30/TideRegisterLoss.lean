import Rule30.TideRegisterReceipt

/-! Repetition over a lossy stationary wire. A persistent request
eventually arrives if sufficiently late deliveries always exist.
The sender must still physically provide these words. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
open Rule30.TideKernel.Watch.RepeatPort (symbol)
open DoubleRelay.Bobbin.Track
variable {z : Row}
variable {s : Wire} {m : Movie}

abbrev Stream := Nat → Bool

def channel (request deliver : Stream) : Wire := fun n =>
  if deliver n then some (request n) else none

def Persistent (request : Stream) :=
  ∀n k,request n=true → n≤k → request k=true

def Fair (deliver : Stream) := ∀n,∃k,n≤k ∧ deliver k=true

variable {request deliver : Stream}

theorem arrived (n : Nat) : channel request deliver n=some true ↔
    request n=true ∧ deliver n=true := by
  unfold channel
  cases request n <;> cases deliver n <;> decide

theorem eventually (h : Link (channel request deliver) m)
    (g : Persistent request) (f : Fair deliver) :
    heard (output m) ↔ ∃n,request n=true := by
  rw [h.detect]
  constructor
  · rintro ⟨n,q⟩
    exact ⟨n,((arrived _).mp q).1⟩
  rintro ⟨n,e⟩
  obtain ⟨k,l,d⟩ := f n
  exact ⟨k,(arrived _).mpr ⟨g _ _ e l,d⟩⟩

theorem bounded (h : Link (channel request deliver) m)
    (g : Persistent request)
    (f : ∀u,∃j,u≤j ∧ j≤u+d ∧ deliver j=true)
    (z : ∀u,u<n → request u=false) (e : request n=true) :
    ∃k,n≤k ∧ k≤n+d ∧ First (output m) (visit k+101) := by
  obtain ⟨j,l,w,r⟩ := f n
  have a := (arrived j).mpr ⟨g n j e l,r⟩
  obtain ⟨k,p,b⟩ := least (P:=fun i => channel request deliver i=some true) ⟨j,a⟩
  have low : n≤k := by
    by_cases q : k<n
    · have v := ((arrived _).mp b).1
      rw [z k q] at v
      contradiction
    omega
  have high : k≤j := by
    by_cases q : j<k
    · exact False.elim (p j q a)
    omega
  exact ⟨k,low,by omega,h.first p b⟩

/-- Send on every lap, erase the first d copies. -/
def delayed (d : Nat) : Wire := fun i => if i<d then none else some true

theorem delayedFirst (d : Nat) :
    First (output (play (delayed d))) (486+22*d) := by
  rw [show 486+22*d=visit d+101 by unfold visit;omega]
  exact (replay _).first (fun k l => by simp [delayed,l]) (by simp [delayed])

theorem ahead (l : t<visit d) : play (delayed d) t=run (row true) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : inputAt (delayed d) (t+1)=none := by
      unfold inputAt delayed visit at *
      split
      · rw [if_pos (by omega)]
      rfl
    rw [play,e,patch,ih (by omega),run]

theorem prelude : wrd (run (row true) 803) 33 8=213 := by
  have q := packedAt untouched 803
  unfold tape at q
  rw [natural _ _ inactive] at q
  rw [fromTape q]
  decide +kernel

/-- Nineteen erasures, then one literal changed cell, with ongoing
requests after contact. -/
theorem oneCell : play (delayed 19) 803=flip (run (row true) 803) (some 27) ∧
    First (output (play (delayed 19))) 904 := by
  refine ⟨?_,delayedFirst 19⟩
  have a : inputAt (delayed 19) 803=some true := by decide +kernel
  rw [show 803=802+1 by decide,play,a,ahead (by decide : 802<visit 19),
    ←run,patch,flip]
  funext i
  dsimp only
  by_cases l : 33≤i ∧ i<41
  · have r : (i-33).toNat<8 := by omega
    have g : ∀j : Fin 8,(symbol true).testBit j.val=
        (if j.val=0 then !(213:Nat).testBit j.val else (213:Nat).testBit j.val) :=
      by decide
    have q : (symbol true).testBit (i-33).toNat=
        (if (i-33).toNat=0 then !(213:Nat).testBit (i-33).toNat else
          (213:Nat).testBit (i-33).toNat) := g ⟨_,r⟩
    rw [←prelude,Center.word_bit _ _ r,show 33+↑(i-33).toNat=i by omega] at q
    rw [if_pos l,q]
    by_cases e : i=33
    · rw [if_pos (by omega),if_pos (by omega)]
    rw [if_neg (by omega),if_neg (by omega)]
  rw [if_neg l,if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
