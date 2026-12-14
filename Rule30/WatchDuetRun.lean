import Rule30.WatchDuetMap
import Rule30.WatchDuetCheck
import Rule30.WatchMotionLoop

/-!
Every command receives the physical output of the preceding command.
The offsets and dates depend only on the code. The two register sites
lie 32 cells apart at all program boundaries.
-/
namespace Rule30.Watched.Control.Motion.Duet

open FeedRail Store

def emit (os : Script) : Program := os.flatMap packet
def text (fs : List Map) : Program := emit (program fs)
def duration (fs : List Map) := time (text fs)
def travel (fs : List Map) := width (text fs)

theorem packets (o : OpCode) :
    (width (packet o),time (packet o)) =
      match o with
      | .turn => (12,30)
      | .cycle => (132,380)
      | .merge => (72,224) := by
  cases o <;> decide +kernel

theorem bounded (os : Script) :
    let m := emit os
    12*os.length≤width m ∧ width m≤132*os.length ∧
    width m≤time m ∧ time m≤380*os.length ∧ time m%2=0 := by
  induction os with
  | nil => simp [emit,width,time]
  | cons o os ih =>
    have b : 12≤width (packet o) ∧ width (packet o)≤132 ∧
        width (packet o)≤time (packet o) ∧ time (packet o)≤380 ∧ time (packet o)%2=0 := by
      have k := packets o
      cases o <;> simp only [Prod.mk.injEq] at k <;> omega
    obtain ⟨a,c,_⟩ := join (packet o) (emit os) (fun _ => false) 0
    dsimp only at ih ⊢
    rw [show emit (o::os)=packet o++emit os by simp [emit],a,c,List.length_cons]
    omega

theorem lengths (fs : List Map) :
    travel fs≤1056*fs.length ∧ travel fs≤duration fs ∧
    duration fs≤3040*fs.length ∧ duration fs%2=0 := by
  have a := bounded (program fs)
  have e := bound fs
  dsimp only [travel,duration,text] at *
  omega

theorem append (f g : List Map) :
    text (f++g)=text f++text g ∧
    travel (f++g)=travel f+travel g ∧ duration (f++g)=duration f+duration g := by
  have k : program (f++g)=program f++program g := by
    induction f with
    | nil => simp [program]
    | cons h f ih => rw [List.cons_append,program,ih,program,List.append_assoc]
  have j : text (f++g)=text f++text g := by rw [text,k,emit,List.flatMap_append];rfl
  obtain ⟨a,b,_⟩ := join (text f) (text g) (fun _ => false) 0
  rw [travel,duration,j]
  exact ⟨rfl,a,b⟩

variable {x : Nat} {i : State}

theorem execute (h : Holds x i) (os : Script) :
    legal (emit os) x=true ∧ Holds (result (emit os) x) (eval os i) := by
  induction os generalizing i x with
  | nil => exact ⟨rfl,h⟩
  | cons o os ih =>
    obtain ⟨a,b⟩ := correct h o
    obtain ⟨u,v⟩ := ih b
    obtain ⟨_,_,_,c,d⟩ := join (packet o) (emit os) (fun _ => false) x
    rw [show emit (o::os)=packet o++emit os by simp [emit],c,d,a,u,eval]
    exact ⟨rfl,v⟩

theorem run_ok (h : Holds x i) (fs : List Map) :
    legal (text fs) x=true ∧ Holds (result (text fs) x) (compute fs i) := by
  have g := execute h (program fs)
  rw [compiled] at g
  exact g

theorem entry (h : Holds x i) (p : Rail) :
    build p x 4=first i ∧ build p x 36=second i := h.cells

theorem visits (h : Holds x i) (f g : List Map) (p : Rail) :
    let z := start (text (f++g)) p x
    let y := run z (duration f)
    let j : Int := ↑(travel g)
    y (j+4)=first (compute f i) ∧ y (j+36)=second (compute f i) := by
  obtain ⟨a,b⟩ := run_ok h f
  dsimp only
  rw [(append f g).1,duration,part a,start,shift,shift,travel,
    show ∀ i j : Int,i+j-i=j by intros;omega,
    show ∀ i j : Int,i+j-i=j by intros;omega]
  exact entry b _

theorem advance (h : Holds x i) (f g : List Map) (op : Map) (p : Rail) :
    let z := start (text (f++op::g)) p x
    let y := run z (duration (f++[op]))
    let j : Int := ↑(travel g)
    y (j+4)=first (op (compute f i)) ∧ y (j+36)=second (op (compute f i)) := by
  have a : compute (f++[op]) i=op (compute f i) := by
    clear h
    induction f generalizing i with
    | nil => rfl
    | cons u f ih => rw [List.cons_append,compute,compute];exact ih
  have b := visits h (f++[op]) g p
  rw [List.append_assoc,List.singleton_append,a] at b
  exact b

end Rule30.Watched.Control.Motion.Duet
