import Rule30.QueueDialFlintWave

/-! One moving channel. Read 0?1?0?????????1?1??????01. Ignore every question mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def ink (v : Nat → Bool) :=
  !v 0 && v 2 && !v 4 && v 14 && v 16 && !v 23 && v 24
def printAt (v : Nat → Bool) (t : Nat) := ink (fun j => v (t+j))

theorem literal (v : Nat → Bool) (t : Nat) :
    printAt v t=true ↔ v t=false ∧ v (t+2)=true ∧ v (t+4)=false ∧
      v (t+14)=true ∧ v (t+16)=true ∧ v (t+23)=false ∧ v (t+24)=true := by
  simp [printAt,ink,and_assoc]

theorem transfer (v w : Nat → Bool) (t : Nat) (e : ∀j≤24,v (t+j)=w (t+j)) :
    printAt v t=printAt w t := by
  simp only [printAt,ink,e 0 (by decide),e 2 (by decide),e 4 (by decide),e 14 (by decide),
    e 16 (by decide),e 23 (by decide),e 24 (by decide)]

theorem residue (a : Bool) (i : Fin 12) (b : Bool) (u v : Nat) (h : u%136=v%136) :
    printAt (wire a i b) u=printAt (wire a i b) v := by
  have f (j : Nat) : wire a i b (u+j)=wire a i b (v+j) := by
    unfold wire trail;rw [Nat.add_mod u j,Nat.add_mod v j,h]
  simp only [printAt,ink,f]

set_option maxHeartbeats 1500000 in
private theorem never :
    ∀i:Fin 12,∀b:Bool,∀t:Fin 136,printAt (wire false i b) t.val=false := by
  decide +kernel

theorem clear (i : Fin 12) (b : Bool) (t : Nat) :
    printAt (wire false i b) t=false := by
  rw [residue _ _ _ t (t%136) (by omega)]
  exact never i b ⟨t%136,by omega⟩

private def times (i : Fin 12) (b : Bool) : Nat × Nat × Nat :=
  [(62,130,130),(61,129,129),(7,75,75),(12,80,80),
   (12,80,80),(5,73,73),(9,77,77),(10,78,78),
   (26,94,94),(25,93,93),(29,88,124),(20,56,97),
   (27,95,95),(28,96,96),(41,109,109),(46,114,114),
   (39,107,107),(46,114,114),(43,111,111),(44,112,112),
   (60,128,128),(59,127,127),(54,90,131),(22,63,122)][2*i.val+b.toNat]!

private theorem visits :
    ∀i:Fin 12,∀b:Bool,let (u,v,w) := times i b
      u≤v ∧ v≤w ∧ w<136 ∧ v≤u+68 ∧ w≤v+68 ∧ u+68≤w ∧
      printAt (wire true i b) u=true ∧ printAt (wire true i b) v=true ∧
      printAt (wire true i b) w=true := by
  decide +kernel

theorem ring (i : Fin 12) (b : Bool) (c : Nat) :
    ∃t,c≤t ∧ t<c+68 ∧ printAt (wire true i b) t=true := by
  have f := visits i b
  generalize times i b=z at f
  obtain ⟨u,v,w⟩ := z
  obtain ⟨a,d,g,h,l,m,r,s,q⟩ := f
  by_cases x : c%136≤u
  · refine ⟨c-c%136+u,by omega,by omega,?_⟩
    rw [residue _ _ _ _ u (by omega),r]
  by_cases y : c%136≤v
  · refine ⟨c-c%136+v,by omega,by omega,?_⟩
    rw [residue _ _ _ _ v (by omega),s]
  by_cases z : c%136≤w
  · refine ⟨c-c%136+w,by omega,by omega,?_⟩
    rw [residue _ _ _ _ w (by omega),q]
  refine ⟨c-c%136+136+u,by omega,by omega,?_⟩
  rw [residue _ _ _ _ u (by omega),r]

def heard (v : Nat → Bool) (c : Nat) :=
  ∃t,c≤t ∧ t<c+68 ∧ printAt v t=true

theorem decode (a : Bool) (i : Fin 12) (b : Bool) (v : Nat → Bool) (c : Nat)
    (e : ∀t,c≤t → t≤c+91 → v t=wire a i b t) : heard v c ↔ a=true := by
  have f (t : Nat) (l : c≤t) (r : t<c+68) : printAt v t=printAt (wire a i b) t :=
    transfer _ _ _ fun _ h => e _ (by omega) (by omega)
  constructor
  · rintro ⟨t,l,r,h⟩
    rw [f _ l r] at h
    cases a
    · rw [clear] at h;exact h
    rfl
  rintro rfl
  obtain ⟨t,l,r,h⟩ := ring i b c
  exact ⟨t,l,r,(f _ l r).trans h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk.Dawn.Flint
