import Rule30.HiddenTileAshLane

/-! The westmost excursion of the selected marker is exactly
three samples at a single fixed site. Every other sample there
is independent of the input bit and the entire eastern suffix. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Gapped (Band)
open Ruler (frame)

def pulse (t : Nat) := t=44 ∨ t=46 ∨ t=48
instance (t : Nat) : Decidable (pulse t) := by unfold pulse;infer_instance
def sample (q : Bool) (t : Nat) :=
  if pulse t then q else (0x100796a68c395c:Nat).testBit t
def input (q : Bool) : Band := ⟨84,Rearm.patch+(q.toNat+2)*2^82⟩

variable {x y : Row} {t n : Nat} {q : Bool}

private theorem bits : ∀q,∀i : Fin 84,(input q).word.testBit i.val=
    if i.val<82 then Rearm.patch.testBit i.val else if i.val=82 then q else true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem scans : ∀ q,∀s : Fin 53,
    ((input q).after s.val).Shows (59-s.val) (sample q s.val) := by decide +kernel

theorem packed (g : Rearm.Feed x n) (v : x (Rearm.pin n)=q) :
    (input q).Has x (Rearm.pin n-82) := by
  intro i hi
  change i<84 at hi
  have b := bits q ⟨i,hi⟩
  dsimp only at b
  rw [b]
  by_cases l : i<82
  · have span : 5521≤Rearm.stop n := by unfold Rearm.stop;omega
    rw [if_pos l,g.1 _ (by unfold Rearm.pin;omega) (by omega),Rearm.pad,
      if_neg (by unfold Rearm.pin;omega),
      show (Rearm.pin n-82+↑i-(Rearm.stop n-17)).toNat=i by unfold Rearm.pin;omega]
  rw [if_neg l]
  rcases show i=82 ∨ i=83 by omega with rfl|rfl
  · rw [if_pos rfl,show Rearm.pin n-82+↑(82:Nat)=Rearm.pin n by omega,v]
  rw [if_neg (by decide),show Rearm.pin n-82+↑(83:Nat)=Rearm.pin n+1 by omega,g.2]

theorem scanned (g : Rearm.Feed x n) (l : t<53) :
    run x t (probe n)=sample (x (Rearm.pin n)) t := by
  have e := ((packed g rfl).run t).showBit (scans _ ⟨t,l⟩)
  dsimp only at e
  rwa [frame,show Rearm.pin n-82+↑(59-t:Nat)+↑t=probe n by unfold probe;omega] at e

theorem shield (a : Rearm.Armed x 1) (b : Rearm.Armed y 1)
    (e : ∀ i<Rearm.pin 1,x i=y i) {j : Int} (u : j<201)
    (l : 43≤t) (h : t<135233) : frame x t j=frame y t j := by
  have same : Rearm.blank x=Rearm.blank y := by
    funext i
    rw [Rearm.blank,Rearm.blank]
    split
    · exact light_cone (fun r _ high => e _ (by unfold Rearm.pin Rearm.stop;omega))
    rfl
  rw [show t=43+(t-43) by omega,Ruler.add,Ruler.add y,
    a.quiet _ (by unfold Direction.strike;omega) _ u,
    b.quiet _ (by unfold Direction.strike;omega) _ u,same]

theorem synchronized (a : Rearm.Armed x 1) (b : Rearm.Armed y 1)
    (e : ∀ i<Rearm.pin 1,x i=y i) (h : t≤140044) :
    run x t (probe 1)=(if pulse t then x (Rearm.pin 1) else run y t (probe 1)) := by
  by_cases l : t<53
  · rw [scanned a.feed l,scanned b.feed l,sample,sample]
    split <;> rfl
  rw [if_neg (by unfold pulse;omega)]
  by_cases u : 201≤probe 1-↑t
  · rw [passed a.feed rfl (by unfold Rearm.elapsed;split <;> omega) u,
      passed b.feed rfl (by unfold Rearm.elapsed;split <;> omega) u]
  by_cases p : t<135233
  · have z := shield a b e (j:=probe 1-↑t) (by omega) (t:=t) (by omega) p
    rwa [frame,frame,Int.sub_add_cancel] at z
  rw [show t=135232+(t-135232) by omega,run_add,run_add y]
  apply light_cone
  intro i _ hi
  have z := shield a b e (j:=i-135232) (t:=135232)
    (by unfold probe Rearm.pin Rearm.stop at hi;omega) (by decide) (by decide)
  rwa [frame,frame,show i-135232+↑(135232:Nat)=i by omega] at z

end Rule30.HiddenTile.Ash
