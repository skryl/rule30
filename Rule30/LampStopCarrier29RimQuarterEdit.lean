import Rule30.LampStopCarrier29RimQuarterTap

/-! The computed threshold cell causally selects either assignment at a fixed age. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter
open Field.Crystal (Hop film Piece)

namespace Threshold.Tap
open Rearm (West preload prep Machine)
variable {x : Row} {n t : Nat} {s : RingScan.Tape} {k : Kind}

theorem paths (k : Kind) :
    ∃cs,Field.Pair.Prime.parts (wordAt k) (train++Pair.flag (bit k)) cs 328 head=true := by
  cases k
  · exact ⟨_,ok0⟩
  · exact ⟨_,ok1⟩
  exact ⟨_,ok2⟩

theorem mounted (h : West x n=receiver s) (i : Nat) (l : i<328) :
    x (-↑(n+i:Nat))=head.testBit i := Rearm.initial h _ l

theorem pressure (l : 2≤n) (a : Shows x n (wordAt k)) (h : West x n=receiver s) :
    Shows x (n+143) (middle k) := by
  let r := 12+2*(wordAt k).length+2*(middle k).length
  have f := Lane.view x r
  have i := (f.history l (u:=wordAt k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j u
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,
      mounted h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]) (entry k)
  rw [Nat.add_assoc] at d
  exact (f.history (by omega) (by unfold r;omega)).mp d.future

theorem stages (a : Shows x (n+143) (middle k)) (h : West x n=receiver s) (l : t≤112) :
    Return.Tap.Band (frame x t) (n+143) (traceAt k t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    intro i q
    rw [traceAt,Nat.testBit_div_two_pow,show n+143+i=n+(i+143) by omega,mounted h _ (by omega)]
  | succ t ih =>
    rw [Ruler.add,traceAt]
    apply (ih (by omega)).next
    have e : t<(middle k).length := Nat.lt_of_lt_of_le l (valid k)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e

theorem ahead (l : 2≤n) (a : Shows x n (wordAt k)) (h : West x n=receiver s) :
    West (frame x 112) (n+328)=preload (train.drop 112) s := by
  have p : West x (n+328)=preload (train.take 112) (preload (train.drop 112) s) := by
    rw [Rearm.farther h]
    have g (u v : Trace) (w : RingScan.Tape) :
        Repeat.unscan (u++v) w=Repeat.unscan v (Repeat.unscan u w) := by
      induction u generalizing w with
      | nil => rfl
      | cons i u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
    rw [preload,←List.take_append_drop 112 train,List.reverse_append,g]
    simp only [List.take_append_drop]
    rfl
  obtain ⟨cs,c⟩ := paths k
  let r := 12+2*(wordAt k).length+2*(train++Pair.flag (bit k)).length
  have f := Lane.view x r
  have i := (f.history l (u:=wordAt k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j q
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,mounted h _ q]) c
  rw [Nat.add_assoc] at d
  have g := (f.history (by omega) (by unfold r;omega)).mp d.future
  have z : Shows x (n+328) (train.take 112) := by
    intro j q
    have e : j<train.length := by rw [List.length_take] at q;omega
    have v := g j (by rw [List.length_append];omega)
    rw [List.getElem_append_left e] at v
    rw [List.getElem_take]
    exact v
  have y := Rearm.release (by omega : 2≤n+328) z p
  rw [show (train.take 112).length=112 by decide] at y
  exact y

def flip (x : Row) (n : Nat) (k : Kind) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x 112) (n+143) (!bit k)

theorem retained (a : Shows x (n+143) (middle k)) :
    Shows (flip x n k) (n+143) ((middle k).drop 112) := by
  have e (r : Int) (h : -↑(n+143:Nat)+1≤r) : flip x n k r=frame x 112 r := by
    rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
  intro t l
  rw [List.length_drop] at l
  have u := a (112+t) (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add] at u
  rw [List.getElem_drop,Quad.Pulse.Beat.Toggle.trit,
    Ruler.same e t _ (by omega),Ruler.same e t _ (by omega)]
  exact u

theorem changedWest (l : 2≤n) (a : Shows x n (wordAt k)) (h : West x n=receiver s) :
    West (flip x n k) (n+143)=prep (changed k) 185 (train.drop 112) s := by
  have d := ahead l a h
  have g := stages (pressure l a h) h (Nat.le_refl 112)
  funext i
  change flip x n k (-↑(n+143+i:Nat))=_
  rw [flip,Quad.Pulse.Beat.Toggle.Meet.force,prep,Rec.concat]
  by_cases v : i<185
  · rw [if_pos v,changed,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and,
      Nat.testBit_xor,show 1=2^0 by rfl,Nat.testBit_two_pow]
    by_cases q : i=0
    · subst i
      rw [if_pos rfl,value];simp
    rw [if_neg (by omega),g _ v,decide_eq_false (by omega : 0≠i),Bool.xor_false]
  rw [if_neg v,if_neg (by omega)]
  have z := congrFun d (i-185)
  change frame x 112 (-↑(n+328+(i-185):Nat))=_ at z
  rw [show n+328+(i-185)=n+143+i by omega] at z
  exact z


theorem turn (l : 2≤n) (a : Shows x n (wordAt k)) (h : West x n=receiver s) :
    frame x 112 (-↑(n+143:Nat))=bit k ∧
    Pair.Signal (frame (flip x n k) 136) (n+328) 0 0 (some (!(bit k))) ∧
    West (frame (flip x n k) 136) (n+328)=s := by
  have p := pressure l a h
  have f := stages p h (Nat.le_refl 112) 0 (by decide)
  rw [value] at f
  obtain ⟨u,r⟩ := Rearm.section_run (by omega) (retained p) (changedWest l a h) ⟨_,onward _⟩
  rw [show (train.drop 112).length=136 by decide] at u r
  exact ⟨f,⟨rfl,by omega,by rw [Ruler.origin];exact u⟩,r⟩

def date (d : Bool) := base d+112
def override (x : Row) (n i : Nat) (d : Bool) := Quad.Pulse.Beat.Toggle.Meet.force
  (frame x (date d)) (n+9860) (!(test d i))

theorem intervene {d : Bool} {i : Nat} {a : List Pair.Twist.Command}
    (h : Machine x n i (place d a s)) :
    frame x (date d) (-↑(n+9860:Nat))=test d i ∧
    Machine (frame (override x n i d) (elapsed d a-date d)) (n+span a)
      (Return.code (Return.tally (!(test d i)) a)) s := by
  obtain ⟨_,g,e⟩ := attached (s:=installation d (Return.body a s)) h
  obtain ⟨u,r⟩ := loaded (by omega) g e
  rw [←(assigned d i).1] at u
  obtain ⟨f,j,y⟩ := turn (by omega) u r
  have z := Return.runBank (by omega) j y
  rw [←Ruler.add,(assigned d i).2] at f
  rw [←Ruler.add,show 136+(632+2839*a.length)=elapsed d a-date d by unfold elapsed date;omega,
      show n+9717+328+(914+3918*a.length)=n+span a by unfold span;omega,
      flip,←Ruler.add,(assigned d i).2] at z
  exact ⟨f,z⟩

end Threshold.Tap

end Adjust.Quarter
end Rule30.LampStop.Carrier29.Rim
