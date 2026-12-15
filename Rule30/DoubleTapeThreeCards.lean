import Rule30.DoubleTapeThreeSync
import Rule30.TwoFeedbackFive

/-!
Three short packet commands widen a family of three independently
selectable eight-cell packets. The same checked prefix transfer works
for arbitrary input and output widths and arbitrary saved lower tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
open Two.Feedback Control Recurrent Routing.Op Rule30.Packet Rule30.Stride
open Rule30.Plan.Packed (join)

def check (m v : Nat) : List Nat → Dense.Steps → Nat → Nat → Bool
  | [],[],n,a => decide (m≤n) && agree m a v
  | q::qs,(w,p)::ps,n,a =>
    let z := join 1 19 q a
    let u := Rule30.Packet.evolve z 13
    let d := Rule30.Stride.parse p
    (elapsed d == 13) && checkSteps u w (19+n) z d && check m v qs ps w u
  | _,_,_,_ => false

theorem run_all {m v n a : Nat} {qs : List Nat} {ps : Dense.Steps}
    {x y : Row} (u : qs.all Dense.safe=true)
    (h : LeftEq x (Dense.load qs y)) (f : Has x 0 n a)
    (ok : check m v qs ps n a=true) :
    LeftEq (Recurrent.frame x qs.length) y ∧ Has (Recurrent.frame x qs.length) 0 m v := by
  induction qs generalizing x ps n a with
  | nil =>
    cases ps with
    | nil =>
      rw [List.length_nil,frame_zero]
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨h,f.replace ok.1 ok.2⟩
    | cons => contradiction
  | cons q qs ih =>
    cases ps with
    | nil => contradiction
    | cons mp ps =>
      rcases mp with ⟨w,p⟩
      rw [List.all_cons,Bool.and_eq_true] at u
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨a',g⟩ := readied (Dense.shielded u.1) h
      have z : Has x (-19) 19 q := a'
      have t := sound (z.append f) ok.1.2
      rw [ok.1.1] at t
      have e : LeftEq (Recurrent.frame x 1) (Dense.load qs y) := by
        intro i hi
        have l := g i hi
        change run x 13 (i+13-19)=_ at l
        rw [show i+13-19=i-6 by omega] at l
        exact l
      have j : Has (Recurrent.frame x 1) 0 w (Rule30.Packet.evolve (join 1 19 q a) 13) := by
        intro i hi
        rw [t _ hi,Recurrent.frame]
        congr 1
        omega
      rw [List.length_cons,Nat.add_comm,frame_add]
      exact ih u.2 e j ok.2

def label (q : Three.State) : Five.State := ([0,4,3] : List Five.State)[q.val]!
def length (q : Three.State) := [16,16,13][q.val]!
def expanded (q : Three.State) := [33746,4071,1607][q.val]!
def commands := [383901,143869,316058]

def plans (q : Three.State) : Dense.Steps :=
  [[(11,"13333"),(14,"13333"),(16,"13333")],
   [(12,"31333"),(15,"13333"),(16,"13333")],
   [(10,"13333"),(13,"13333"),(13,"33331")]][q.val]!

theorem safe : commands.all Dense.safe=true := by decide +kernel

theorem tested (q : Three.State) :
    check (length q) (expanded q) commands (plans q) 8 (Five.packet (label q))=true := by
  decide +revert +kernel

theorem expanded_card {x y : Row} {q : Three.State}
    (h : Five.Held x (Dense.load commands y) (label q)) :
    (∀ i< -18, run x 39 i=y (i+18)) ∧ Fits (run x 39) (-18) (length q) (expanded q) := by
  obtain ⟨a,f⟩ := run_all (y:=y) (ps:=plans q) safe h.base h.data (tested q)
  constructor
  · intro i hi
    have e := a (i+18) (by omega)
    change run x 39 (i+18-18)=_ at e
    rwa [Int.add_sub_cancel] at e
  intro i hi
  have e := (f i hi).symm
  change run x 39 (0+↑i-18)=_ at e
  rwa [show (0:Int)+↑i-18= -18+↑i by omega] at e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
