import Rule30.QueueVetoDistinctCode

/-! A compact reader using the later slot 1927 on every input.
The stationary terminal sees every tick independently of this schedule. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable (a b : Bool)

def elapsed (t : Nat) :=
  if t<640 then t else if view a b 512 4 then t+640 else t+1280
def scene : View := fun t i => view a b (elapsed a b t) i
def stamp (k : Nat) := Needle.walk program (scene a b) 4 k
def dateOf (k : Nat) := elapsed a b (stamp a b k).date

theorem strict {i j : Nat} (l : i<j) : elapsed a b i<elapsed a b j := by
  unfold elapsed
  by_cases f : i<640 <;> by_cases g : j<640 <;> cases view a b 512 4 <;> simp [f,g] <;> omega

theorem same (t : Nat) (i : Fin 7) : scene a b t i.val=view a b t i.val := by
  unfold scene elapsed
  split
  · rfl
  split
  · exact repeatsOf (start a b) t 640 i (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i.val+1≤7 by omega)) (by decide))
  exact repeatsOf (start a b) t 1280 i (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i.val+1≤7 by omega)) (by decide))

theorem clock : Counts (scene a b) 7 := by
  intro i h t l
  let j : Fin 7 := ⟨i,h⟩
  rw [same _ _ _ j,same _ _ _ j,same _ _ _ j]
  exact rawCountsOf (start a b) i h t l

theorem present (i : Fin 7) : scene a b 0 i.val=rankBit a b i.val :=
  (same a b _ i).trans (bitsOf (start a b) i)

theorem loaded : Loaded (scene a b) (word a b) := by
  intro i h
  change i<4 at h
  rw [present _ _ ⟨i,by omega⟩]
  rcases i with _|_|_|_|i <;> first | rfl | omega

theorem appointment (i : Fin 6) :
    stamp a b i.val=Needle.book (rankBit a b) i.val (tape a b i.val) := by
  have h := Both.reached a b i
  have f := Needle.dates (loaded a b) (p:=program) (k:=i.val)
    (Needle.smaller (clock a b) h.2) (Veil.earlier_live _ _ _ h.1)
  refine f.trans ?_
  change Needle.book (scene a b 0) i.val (tape a b i.val)=_
  rw [Needle.book,Needle.book,Needle.pack_eq _ _ (M:=scene a b 0) (N:=rankBit a b) (fun j _ v =>
    present a b ⟨j,Nat.lt_of_lt_of_le v h.2⟩)]

theorem heads (i : Fin 6) :
    Needle.head (scene a b) i.val (stamp a b i.val)=(tape a b i.val).head?.getD false :=
  Needle.physical (loaded a b) (Needle.smaller (clock a b) (Both.reached a b i).2) (Both.reached a b i).1

theorem orders (i : Fin 5) :
    let due := Needle.due i.val (stamp a b (i.val+1)).extent
    dateOf a b i.val<elapsed a b due ∧ elapsed a b due<dateOf a b (i.val+1) := by
  have e := Both.reached a b ⟨i.val+1,by omega⟩
  have l := Needle.order (loaded a b) (k:=i.val) (p:=program)
    (Needle.smaller (clock a b) e.2) (Both.reached a b ⟨i.val,by omega⟩).1
  exact ⟨strict a b l.1,strict a b l.2⟩

theorem write (i : Fin 6) :
    Needle.write program (scene a b) i.val (stamp a b i.val)=
      Veil.issue program i.val ((tape a b i.val).head?.getD false) := by
  rw [Needle.write,heads]

theorem fourth : stamp a b 4=⟨6,512⟩ := by
  refine (appointment a b 4).trans ?_
  cases a <;> cases b <;> decide +kernel

theorem fifth : stamp a b 5=if a then ⟨7,1280⟩ else ⟨6,640⟩ := by
  refine (appointment a b 5).trans ?_
  cases a <;> cases b <;> decide +kernel

theorem firstBit : view a b 512 4=a := by
  have z : Needle.head (scene a b) 4 (stamp a b 4)=(tape a b 4).head?.getD false := heads a b 4
  rw [fourth,Needle.head,(Both.generated a b).1] at z
  exact z

theorem times : dateOf a b 4=512 ∧ dateOf a b 5=1920 := by
  rw [dateOf,dateOf,fourth,fifth,elapsed,elapsed,firstBit]
  cases a <;> decide

theorem secondBit : view a b 1920 5=b := by
  have z : Needle.head (scene a b) 5 (stamp a b 5)=(tape a b 5).head?.getD false := heads a b 5
  rw [Needle.head,scene,←dateOf,(times a b).2,(Both.generated a b).2.1] at z
  exact z

theorem contacts :
    run (row a b) 519 375941=a ∧ run (row a b) 1927 377347=b := by
  have j := firstBit a b
  have k := secondBit a b
  unfold view viewOf Ruler.frame at j k
  rw [measurements.1] at j k
  exact ⟨j,k⟩

end Rule30.QueueVeto.Distinct
