import Rule30.HiddenTileHollyBridgePulse

/-! A uniform startup for finite command prefixes. The same
input pins work with either the finite or the infinite feed. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Fir (view)
open Ivy.Bud (Stored)
open Direct (raw commands)
open Rotor.Front.Pair.Compass (stock bit)

def segment (f : Feed) (k : Nat) : Nat → Codebook
  | 0 => []
  | n+1 => f k :: segment f (k+1) n
def line (f : Feed) (n : Nat) := batch commands (tape (segment f 0 n))
def row (f : Feed) (n : Nat) (i : Value) : Row := fun j =>
  if j<72 then line f n (j-72) else (raw i).testBit (j-72).toNat
def Pins (x : Row) (f : Feed) (n : Nat) (i : Value) :=
  Stored (view x 72) (line f n) 12 (raw i)

variable {x : Row} {f : Feed} {n k t : Nat} {i : Value}

theorem segment.length (f : Feed) (k n : Nat) : (segment f k n).length=n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [segment,List.length_cons]
    exact congrArg Nat.succ (segment.length f (k+1) n)

theorem segment.join (f : Feed) (k m n : Nat) :
    segment f k (m+n)=segment f k m++segment f (k+m) n := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add,Nat.add_zero,segment,List.nil_append]
  | succ m ih =>
    rw [Nat.succ_add,segment,segment,List.cons_append,ih,show k+1+m=k+(m+1) by omega]

theorem segment.eval (f : Feed) (i : Value) (k n : Nat) :
    Holly.eval (segment f k n) i=state f k i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (ms : Codebook) (m : Map) (i : Value) :
        Holly.eval (ms++[m]) i=m (Holly.eval ms i) := by
      induction ms generalizing i with
      | nil => rfl
      | cons h ms ig =>
        rw [List.cons_append,Holly.eval,Holly.eval,ig]
    rw [segment.join f k n 1,segment,segment,e,ih,state]

theorem segment.value (f : Feed) (i : Value) (h : k≤n) :
    Serial.value (segment f 0 n) i k=state f 0 i k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Serial.value,segment.join]
  have t := @List.take_left Map (segment f 0 k) (segment f (0+k) m)
  rw [segment.length] at t
  rw [t,segment.eval]

theorem mounted (f : Feed) (n : Nat) (i : Value) : Pins (row f n i) f n i := by
  constructor
  · intro j l
    rw [view,row,if_pos (by omega),show (72:Int)+j-72=j by omega]
  intro j _
  rw [view,row,if_neg (by omega),show (72+(0+(↑j:Int))-72).toNat=j by omega]

theorem carry {y : Row} (g : Stored (view x 72) (batch commands y) 12 (raw i)) :
    Packet (run x 156) y (Direct.encode i) := by
  have h := @route (view x 72) y commands (Direct.plans i) 12 (raw i)
    (Holly.width (Holly.entry (Direct.encode i))) (data (Holly.entry (Direct.encode i)))
    Direct.safe g (Direct.checked i)
  rw [show commands.length=12 by decide] at h
  have e : Recurrent.frame (view x 72) 12=run x 156 := by
    funext j
    rw [Recurrent.frame,Fir.view_run,view,show (72:Int)+(j-6*↑(12:Nat))=j by omega]
  rwa [e] at h

theorem Pins.after (g : Pins x f n i) :
    Loaded (run x 156) (segment f 0 n) (Direct.encode i) := carry (y:=tape (segment f 0 n)) g

theorem Pins.final (g : Pins x f n i) (j : Int) (l : j< -819) :
    run x (Direct.date n) j=stock 99 (j+790) := by
  have h := g.after.final j l
  rwa [segment.length,←run_add] at h

theorem Pins.exterior (g : Pins x f n i) (u : Nat) :
    x (left (Direct.date n)-1-↑u)=bit (-↑u) := outside g.final u

theorem Pins.early (g : Pins x f n i) (l : t<156) : ¬found x t := by
  intro h
  let d := 1121-t
  have e : t+d=1121 := by unfold d;omega
  apply conflict (label (Direct.encode i)) (d:=d) (by omega)
  · intro j
    have z := g.after.beat (327+j.val) (Or.inl (by omega))
    rw [←h _ (by omega),←Nat.add_assoc,e]
    rw [←run_add,←Nat.add_assoc,show 156+965=1121 by decide] at z
    exact z
  intro _
  rw [←h _ (by omega),show t+(d-63)=1058 by omega]
  have z := g.after.blank
  rw [←run_add] at z
  exact z

theorem Pins.vertical (g : Pins x f n i) (t : Nat) :
    found x t ↔ ∃k,k≤n ∧ t=Direct.date k ∧ state f 0 (Direct.encode i) k=4 := by
  by_cases l : t<156
  · constructor
    · exact fun h => False.elim (g.early l h)
    rintro ⟨_,_,rfl,_⟩
    unfold Direct.date at l
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  have h : found x (156+s) ↔ found (run x 156) s := by
    simp only [found,Nat.add_assoc,run_add]
  rw [h,g.after.vertical,segment.length]
  apply exists_congr
  intro k
  rw [Direct.date,Nat.add_left_cancel_iff]
  by_cases a : k≤n
  · rw [segment.value _ _ a]
  simp [a]

theorem Pins.spatial (g : Pins x f n i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,k≤n ∧ t=Direct.date k ∧ state f 0 (Direct.encode i) k=4 := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,l,rfl,q⟩
  rw [Direct.date,run_add,g.after.spatial,segment.length]
  exact ⟨k,l,rfl,(segment.value _ _ l).trans q⟩

theorem Pins.finalSpatial (g : Pins x f n i) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=Direct.date n ∧ state f 0 (Direct.encode i) n=4 := by
  by_cases h : t<156
  · constructor
    · intro q
      exact False.elim (g.early h (fun u l => finalConfirmed q u (by omega)))
    rintro ⟨rfl,_⟩
    unfold Direct.date at h
    omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 156≤t by omega)
  rw [run_add,g.after.finalSpatial,segment.length,segment.eval,Direct.date,Nat.add_left_cancel_iff]

end Rule30.HiddenTile.Holly.Home.Serial
