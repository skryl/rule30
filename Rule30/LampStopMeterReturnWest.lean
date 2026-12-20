import Rule30.LampStopMeterReturnGate

/-!
The common return lane. A live high avoids one charge. A low adds
one, after which the marker is restored to true. Increasing r adds
a long ordinary clock strip without changing the decision.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Field.Machine.Finite.Beacon.Landing
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Grid.Revisit.Visit.Dispatch.Return (pair lead send Trigger fire)

def wire (r : Nat) := List.replicate r true
def fixed := Grid.Revisit.Visit.Dispatch.Return.pair ++ Charge.word true ++ Cap.normalize
def route (r : Nat) := fixed ++ wire r
def east (r : Nat) := 486+20*r
def delay (r : Nat) (d : Bool) := 25+r+(!d).toNat
def date (r : Nat) := due 5 (25+r) true
def base (r : Nat) : Row := fun j =>
  prefixTape (route r) Ripple.tail (↑(east r)-j).toNat
def target (r : Nat) := Cap.close (date r) (base r)

variable {x y : Row} {r : Nat} {d : Bool}

theorem size (r : Nat) : width (wire r)=20*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [wire,List.replicate_succ,width,←show wire r=List.replicate r true from rfl,ih,
      show extent true=20 by rfl];omega

theorem long (r : Nat) : width (route r)+20=east r := by
  rw [route,count,size,show width fixed=466 by rfl,east];omega

theorem passes (r : Nat) : Works (register true) (register true) (wire r) r := by
  induction r with
  | zero => exact Tap.identity _
  | succ r ih =>
    rw [wire,List.replicate_succ,Nat.add_comm]
    exact Link.e94.follow ih

theorem acts (r : Nat) (d : Bool) : Works (lead d) (register true) (route r) (delay r d) := by
  rw [←show 1+Charge.toll true (!d)+15+r=delay r d by simp [delay,Charge.toll];omega]
  exact Works.follow (Works.follow (Works.follow (send d) (Charge.action true (!d))) (Cap.reset (!d))) (passes r)

theorem unrolled (r : Nat) : prefixTape (wire r) Ripple.tail=Ripple.tail := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [wire,List.replicate_succ,prefixTape,←show wire r=List.replicate r true from rfl,ih]
    funext i
    rw [Rec.concat]
    split
    · rename_i l
      change (Field.raw true).testBit i=(Ripple.code true false).testBit (i%20)
      change i<20 at l
      rw [Nat.mod_eq_of_lt l]
      rfl
    rename_i l
    change (Ripple.code true false).testBit ((i-20)%20)=(Ripple.code true false).testBit (i%20)
    rw [show (i-20)%20=i%20 by change ¬i<20 at l;omega]

theorem clock (r : Nat) (j : Int) (l : j≤20+20*↑r) :
    base r j=wallpaper j := by
  rw [base,route,pack,unrolled,show (↑(east r)-j).toNat=
    width fixed+(20+20*↑r-j).toNat by unfold east;rw [show width fixed=466 by rfl];omega,
    late,wallpaper,show (-j%20).toNat=(20+20*↑r-j).toNat%20 by omega]
  have g : ∀u : Fin 20,picture u 0=(Ripple.code true false).testBit u := by decide +kernel
  exact (g ⟨_,by omega⟩).symm

theorem normal (r : Nat) (j : Int) (l : 0≤j) (u : j≤20+20*↑r) :
    target r j=wallpaper j := by rw [target,Cap.close,if_neg (by omega),clock _ _ u]

theorem entry (h : Trigger x (east r) d) (p : ∀j : Int,j≤↑(east r) → x j=base r j) :
    Tap.Entry x 20 (delay r d) true := by
  intro n
  let z := line x (n+14+east r)
  have q : drop z (n+14)=prefixTape (route r) Ripple.tail := by
    funext j
    unfold z
    rw [drop,line,p _ (by omega),base,
      show (↑(east r)-(↑(n+14+east r:Nat)-↑(n+14+j:Nat)):Int).toNat=j by omega]
  obtain ⟨⟨g,_⟩,u⟩ := acts r d (by omega : 2≤n+14) (fire h n) q Ripple.stable
  have v : Running z (n+14+width (route r)) (delay r d) true := ⟨u,g⟩
  refine ⟨n+14+width (route r),by omega,by omega,?_⟩
  rw [Nat.add_assoc (n+14),long]
  exact v

theorem receive (h : Trigger x (east r) d) (p : ∀j : Int,j≤↑(east r) → x j=target r j) :
    Cap.rings x ↔ d=true := by
  let y : Row := fun j => if j≤↑(east r) then base r j else x j
  have v : Trigger y (east r) d := by
    intro i l
    unfold y
    rw [if_neg (by omega)]
    exact h _ l
  have q := entry v (fun _ l => if_pos l)
  have w (j : Int) (l : j≤20) : y j=wallpaper j := by
    unfold y
    rw [if_pos (by unfold east;omega),clock _ _ (by omega)]
  have z : Cap.close (date r) y=x := by
    funext j
    unfold Cap.close y
    by_cases t : j≤↑(east r)
    · rw [p _ t,target,Cap.close,if_pos t]
    rw [if_neg (by omega),if_neg t]
  rw [←z,date,Cap.zero w q (by unfold delay;omega)]
  cases d <;> simp [delay]

end Field.Machine.Finite.Beacon.Landing
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
