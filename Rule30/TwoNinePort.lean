import Rule30.TwoNinePair
import Rule30.TwoNineStreamPeriod

/-! Load two independent trits with four direct pins. A common 39-tick
prefix maps all nine assignments bijectively onto the live states. -/
namespace Rule30.Two.Feedback.Nine.Port
open Recurrent Control Packet Plan.Packed Routing.Op
set_option Elab.async false


def payload (x y : Trit) : Nat := 4936+4*(x.val%2)+32*(x.val/2)+128*(y.val%2)+16*(y.val/2)
def state (x y : Trit) : State := [4,6,0,5,3,1,8,2,7][(pair x y).val]!
def unpack (s : State) : State := [2,5,7,4,0,3,1,8,6][s.val]!

theorem recover (x y : Trit) : unpack (state x y)=pair x y := by decide +revert +kernel
theorem cover (s : State) : state (low (unpack s)) (high (unpack s))=s := by decide +revert +kernel

theorem identify {x y u v : Trit} : state x y=state u v ↔ x=u ∧ y=v := by
  constructor
  · intro e
    apply pair_eq.mp
    rw [←recover,←recover,e]
  rintro ⟨rfl,rfl⟩
  rfl

def loader := [332238,288470,288470]
def step (q a : Nat) := evolve (join 1 19 q a) 13

private theorem check (x y : Trit) :
    agree (width (state x y)) (step 288470 (step 288470 (step 332238 (payload x y))))
      (packet (state x y))=true := by decide +revert +kernel

private theorem advance {w r : Row} {q n a : Nat} {qs : List Nat} (s : Dense.safe q=true)
    (h : LeftEq w (Dense.load (q::qs) r)) (k : Has w 0 (n+7) a) :
    LeftEq (frame w 1) (Dense.load qs r) ∧ Has (frame w 1) 0 n (step q a) := by
  obtain ⟨f,g⟩ := readied (Dense.shielded s) h
  constructor
  · intro i l
    have u := g i l
    change run w 13 (i+13-19)=_ at u
    rw [show i+13-19=i-6 by omega] at u
    exact u
  have z : Has w (-19) 19 q := f
  have v := (z.append k).after (m:=n) 13 (by omega)
  intro i l
  rw [step,v _ l,frame]
  congr 1
  omega

theorem enter {w r : Row} {x y : Trit} (h : LeftEq w (Dense.load loader r))
    (k : Has w 0 35 (payload x y)) : Held (frame w 3) r (state x y) := by
  have z := Key.safe 1
  change [332238,288470,288470].all Dense.safe=true at z
  rw [List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at z
  have a := z.1
  have b := z.2.1
  unfold loader at h
  obtain ⟨p,u⟩ := advance (n:=28) a h k
  obtain ⟨g,v⟩ := advance (n:=21) b p u
  obtain ⟨e,f⟩ := advance (n:=14) b g v
  rw [show 3=1+(1+1:Nat) by decide,frame_add,frame_add]
  exact ⟨e,f.replace (width_le _) (check x y)⟩

end Rule30.Two.Feedback.Nine.Port
