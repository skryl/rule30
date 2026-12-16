import Rule30.DoubleRelayBobbinCrossProbe
import Rule30.DoubleRelayBobbinCrossEdit
import Rule30.CompassSirenRetryTime
import Rule30.CompassQueueLampMark

/-! The two-register table on the standard moving Queue. The observer
authenticates each opening externally. The selected head bits themselves
are literal cells on the same unedited Rule 30 orbit. -/
namespace Rule30.DoubleRelay.Bobbin.Cross
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open ForwardLoom.Bobbin (copies)
open Ruler (frame)
set_option Elab.async false

def seed (c : Control) (x y : Nat) :=
  (Queue.code (program c)).row (firstWord (pair x y))
def panel (c : Control) := Queue.panel (program c)
def current (c : Control) (x y t : Nat) :=
  line (program c) (firstWord (pair x y)) t
def Visit (c : Control) (x y t u : Nat) :=
  Siren.Visit (program c) (seed c x y) t u
def moment (c : Control) (t u : Nat) :=
  u+(panel c).P*Queue.skip (3*t) false
def sample (c : Control) (x y t u : Nat) :=
  run (seed c x y) (moment c t u) ((panel c).tap (3*t+1)+↑(moment c t u))

variable {c : Control} {x y t u : Nat}

theorem real (e : current c x y t≠[]) : ∃u≥t,Visit c x y t u := by
  obtain ⟨s,h⟩ := Siren.complete (m:=t)
    (Queue.ready (program c) (firstWord (pair x y))) e
  exact ⟨s,(Siren.sound (Queue.ready _ _) h).1,h⟩

theorem row (v : Visit c x y t u) :
    frame (seed c x y) u=(panel c).deck (3*t) (current c x y t) := by
  have h : (CTS.initial (program c) (firstWord (pair x y))).phase=Queue.phase (program c) 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,Queue.encoded]
  exact g

theorem sampled (v : Visit c x y t u) :
    sample c x y t u=true ↔ (current c x y t).head?=some true := by
  change frame (seed c x y) (u+(panel c).P*Queue.skip (3*t) false)
    ((panel c).tap (3*t+1))=true ↔ _
  rw [Ruler.add,row v,Queue.Panel.deck,←Queue.Panel.after,Queue.Panel.clock,Queue.Lamp.head]

def Packed (c : Control) (x y t : Nat) (out : Word) :=
  ∃u≥t,Visit c x y t u ∧ sample c x y t u=true ∧
    ∃tail,current c x y t=true::tail ∧ current c x y (t+1)=tail++out

theorem packed (k : Nat) (out : Word)
    (e : writes c (first c (state c (pair x y) k)) t out) :
    Packed c x y (clock c (pair x y) k+t) out := by
  obtain ⟨tail,a,b⟩ := e
  have d (i : Nat) : current c x y (clock c (pair x y) k+i)=
      (iterateSource CTS.next (first c (state c (pair x y) k)) i).tape := by
    change (iterateSource CTS.next (first c (pair x y)) _).tape=_
    rw [Code.plus,reached]
  have z := (d t).trans a
  obtain ⟨w,l,v⟩ := real (by rw [z];simp : current c x y (clock c (pair x y) k+t)≠[])
  exact ⟨w,l,v,(sampled v).mpr (by rw [z];rfl),tail,z,by rw [Nat.add_assoc,d,b]⟩

theorem packedX (c : Control) (x y k i : Nat)
    (l : i<(state c (pair x y) k).x) :
    Packed c x y (clock c (pair x y) k+8*i)
      (copies A (scale c.x (state c (pair x y) k).p)) :=
  packed k _ (xWrite _ _ _ l)

theorem packedB (c : Control) (x y k i : Nat)
    (l : i<(mid c (state c (pair x y) k)).y) :
    Packed c x y (clock c (pair x y) k+(bTime c (state c (pair x y) k)+8*i+3))
      (copies Y (scale c.y (state c (pair x y) (k+1)).p)) := by
  rw [successor]
  exact packed k _ (bWrite _ _ _ l)

def Read (x y t : Nat) (b : Bool) :=
  ∃u≥t,Visit free x y t u ∧ sample free x y t u=b ∧
    ∃tail,current free x y t=b::tail ∧
      current free x y (t+1)=tail++(if sample free x y t u then table (program free) t else []) ∧
      (current free x y (t+1)≠tail ↔ sample free x y t u=true)

private theorem active (t : Nat) : table (program free) t≠[] := by
  have all : ∀i : Fin 8,(program free).rules i≠[] := by decide
  exact all _

theorem reading (x y t : Nat) (b : Bool) (h : Head (pair x y) t b) :
    Read x y t b := by
  change (current free x y t).head?=some b at h
  obtain ⟨tail,e⟩ : ∃tail,current free x y t=b::tail := by
    cases u : current free x y t with
    | nil => rw [u] at h;contradiction
    | cons d w =>
      rw [u] at h
      exact ⟨w,by rw [show d=b from Option.some.inj h]⟩
  obtain ⟨w,l,v⟩ := real (by rw [e];simp : current free x y t≠[])
  have p : sample free x y t w=b := by rw [Bool.eq_iff_iff,sampled v,h];simp
  refine ⟨w,l,v,p,tail,e,?_⟩
  rw [p,current,tick,←current,e]
  cases b <;> simp [takeOne,active]

def Receipts (x y k : Nat) (b : Bool) :=
  let s := pair x y
  let u := state free s k
  let t := clock free s k
  Read x y (t+probeY u) b ∧ Read x y (t+probeX u) b ∧
    t+probeY u<t+probeX u ∧ t+probeX u<clock free s (k+1)

theorem paired (x y k : Nat) (a : 0<x) (b : 0<y) :
    Receipts x y k (mode (pair x y) k) := by
  obtain ⟨d,e,f⟩ := observe x y k a b
  exact ⟨reading _ _ _ _ d,reading _ _ _ _ e,f⟩

theorem recurring (x y j : Nat) (a : 0<x) (b : 0<y) (h : x≠y) (v : Bool) :
    ∃k≥j,j≤clock free (pair x y) k ∧ Receipts x y k v := by
  obtain ⟨k,l,e⟩ := bothModes x y h j v
  have m : k≤clock free (pair x y) k := by
    clear l e
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have d := (liveState x y k a b).2.1
      rw [total,cost,ticks]
      omega
  exact ⟨k,l,Nat.le_trans l m,by rw [←e];exact paired _ _ _ a b⟩

end Rule30.DoubleRelay.Bobbin.Cross
