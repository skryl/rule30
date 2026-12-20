import Rule30.BobbinLogicTailBoundaryPulseProgram
import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgramPeriod

/-! Infinite instruction stock. For eventually repeating operands
the initial tape itself is ultimately periodic. The first site of
every receiver is generated during that same orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Nand.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Machine (localBack localJoin localField)

variable {x y : Tape} {k : Nat}

private theorem cap_local (h : ∀j<k,x j=y j) :
    ∀j<511+k,cap x j=cap y j := by
  have u := localJoin Gate.cycle.head.testBit 13
    (localBack Gate.cycle.prior (localField Pair.bridge (localBack (stack 4) h)))
  have v := localJoin (BoundaryPin.head false).testBit 18
    (localBack BoundaryPin.prior (localField BoundaryPin.body (localBack (stack 19) u)))
  have w : ∀j<450+k,drop (socket false x) 1 j=drop (socket false y) 1 j := by
    intro j l
    apply v
    rw [show width Pair.bridge=70 from rfl,show width BoundaryPin.body=350 from rfl]
    omega
  have r := localJoin Arm.word.testBit 61 (localBack Arm.prior w)
  rw [←Nat.add_assoc] at r
  exact r

theorem local_slot (b : Bool) (h : ∀j<k,x j=y j) :
    ∀j<1599+k,slot b x j=slot b y j := by
  have a := localJoin Select.word.testBit 8
    (localBack Select.lead (localField Select.body (localBack (stack 21) (cap_local h))))
  have d := localJoin (head b).testBit 40
    (localBack lead (localField body (localBack (stack 26) a)))
  have t := localField Meter.Part.u2.word (localBack (stack 10) d)
  rw [show width Meter.Part.u2.word=186 from rfl,show width body=476 from rfl,
    show width Select.body=378 from rfl] at t
  simp only [←Nat.add_assoc] at t
  exact t

abbrev Ops := Nat → Bool

def prep (f : Ops) (j : Nat) : Nat → Tape
  | 0 => blank
  | r+1 => slot (f j) (prep f (j+1) r)

def code (f : Ops) (j : Nat) : Tape := fun i => prep f j (i+1) i

theorem prefixEq (f : Ops) (j k m i : Nat) (l : i<k) (e : k≤m) :
    prep f j k i=prep f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact local_slot (k:=k) (f j) (fun r hr => ih _ _ r hr (by omega)) _ (by omega)

theorem openCode (f : Ops) (j : Nat) :
    code f j=slot (f j) (code f (j+1)) := by
  funext i
  change prep f j (i+1) i=_
  exact local_slot (k:=i) (f j)
    (fun r hr => (prefixEq f (j+1) (r+1) i r (by omega) hr).symm) i (by omega)

theorem same {f g : Ops} {j k : Nat} (h : ∀i,f (j+i)=g (k+i)) :
    code f j=code g k := by
  have e (m : Nat) : prep f j m=prep g k m := by
    induction m generalizing j k with
    | zero => rfl
    | succ m ih =>
      rw [prep,prep,show f j=g k from h 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,h])]
  funext i
  exact congrFun (e (i+1)) i

def state (f : Ops) (a : Bool) : Nat → Bool
  | 0 => a
  | j+1 => result (state f a j) (f j)

def input (f : Ops) (a : Bool) := Machine.Fixed.supply 0 a (cap (code f 0))

theorem ready (f : Ops) (a : Bool) (j : Nat) :
    Ready (steps (input f a) (date j)) (ray j) (state f a j) (code f j) := by
  induction j with
  | zero =>
    obtain ⟨g,d⟩ := Machine.Fixed.start 0 a (cap (code f 0))
    exact write (a:=a) (by decide) g.mark d
  | succ j ih =>
    rw [openCode] at ih
    have v := (step (by unfold ray;omega) ih).2.2.2
    rw [←steps_add,show date j+1063=date (j+1) by unfold date;omega,
      show ray j+1599=ray (j+1) by unfold ray;omega] at v
    exact v

theorem raw (f : Ops) (a : Bool) (j : Nat) :
    Rule30.run (row (input f a)) (42+1063*j) (-34-536*(j:Int))=state f a j := by
  have v : atTime (input f a) (date j) (ray j)=state f a j := by
    rw [run_eq]
    exact (ready f a j).bit
  simp only [atTime,Cascade.frame,Int.zero_add,date,ray] at v
  rw [show (↑(42+1063*j:Nat)-↑(76+1599*j:Nat):Int)= -34-536*↑j by omega] at v
  exact v

theorem sameTail (f : Ops) (a : Bool) (j : Nat) :
    drop (steps (input f a) (date j)) (ray j+1)=drop (socket false (code f j)) 1 := by
  funext i
  have z := congrFun (ready f a j).stock (1+i)
  rw [socket,BoundaryPin.pin,if_neg (by omega : 1+i≠0)] at z
  rw [drop,Nat.add_assoc]
  exact z

theorem periodic (f : Ops) (j r : Nat) (l : j<r) (e : ∀i,f (r+i)=f (j+i)) :
    ∃b p,0<p ∧ b+p≤16+2^(ray r+1+2*date r) ∧ ∀a,Repeats (input f a) b p := by
  have h := sameTail f false r
  rw [same e,←sameTail f false j] at h
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (show ray j+1≤ray r+1 by unfold ray;omega)
  rw [g] at h
  obtain ⟨b,p,pos,bnd,t⟩ := Renew.periodic (show date j≤date r by unfold date;omega)
    (show 0<k by unfold ray at g;omega) h
  rw [←g] at bnd
  refine ⟨16+b,p,pos,by omega,?_⟩
  intro a i hi
  have y := t i (by omega)
  simp only [input,Machine.Fixed.supply,Rec.concat,if_neg (show ¬i<16 by omega),
    if_neg (show ¬i+p<16 by omega)] at y ⊢
  exact y

end Field.Pair.BoundaryPulse.Nand.Stream

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
