import Rule30.DuetPulseCheck
import Rule30.DuetCode

/-!
Uniform physical clock for all 256 maps. The output of one program
is the actual starting payload for its successor. Running time, shift
and initial placement depend only on the length of the program.
-/
namespace Rule30.Watched.Control.Motion.Duet.Sync

open Store FeedRail

def press : List Key → Program
  | [] => []
  | o::os => block o++press os

def tape : List Map → Program
  | [] => []
  | f::fs => press (keys f) ++ tape fs

def prepare (fs : List Map) := init++tape fs

theorem press_size (ks : List Key) :
    width (press ks)=132*ks.length ∧ time (press ks)=380*ks.length := by
  induction ks with
  | nil => simp [press,width,time]
  | cons k ks ih =>
    obtain ⟨a,b,_⟩ := join (block k) (press ks) (fun _ => false) 0
    rw [press,a,b,(size k).1,(size k).2,ih.1,ih.2,List.length_cons]
    omega

theorem shape (fs : List Map) :
    width (tape fs)=1056*fs.length ∧ time (tape fs)=3040*fs.length := by
  induction fs with
  | nil => simp [tape,width,time]
  | cons f fs ih =>
    obtain ⟨a,b,_⟩ := join (press (keys f)) (tape fs) (fun _ => false) 0
    obtain ⟨c,d⟩ := press_size (keys f)
    rw [tape,a,b,c,d,ih.1,ih.2,eight,List.length_cons]
    omega

theorem prep (fs : List Map) :
    width (prepare fs)=60+1056*fs.length ∧ time (prepare fs)=150+3040*fs.length := by
  obtain ⟨a,b,_⟩ := join init (tape fs) (fun _ => false) 0
  rw [prepare,a,b,init_size.1,init_size.2,(shape fs).1,(shape fs).2]
  exact ⟨rfl,rfl⟩

theorem separate (f g : List Map) : tape (f++g)=tape f++tape g := by
  induction f with
  | nil => simp [tape]
  | cons a f ih => rw [List.cons_append,tape,ih,tape,List.append_assoc]

variable {x : Nat} {i : State}

theorem pulses_ok (h : Holds x i) (ks : List Key) :
    legal (press ks) x=true ∧ Holds (result (press ks) x) (predict ks i) := by
  induction ks generalizing i x with
  | nil => exact ⟨rfl,h⟩
  | cons k ks ih =>
    obtain ⟨a,b⟩ := sound_key h k
    obtain ⟨u,v⟩ := ih b
    obtain ⟨_,_,_,c,d⟩ := join (block k) (press ks) (fun _ => false) x
    rw [press,c,d,a,u,predict]
    exact ⟨rfl,v⟩

theorem run_ok (h : Holds x i) (fs : List Map) :
    legal (tape fs) x=true ∧ Holds (result (tape fs) x) (compute fs i) := by
  induction fs generalizing i x with
  | nil => exact ⟨rfl,h⟩
  | cons f fs ih =>
    obtain ⟨a,b⟩ := pulses_ok h (keys f)
    rw [all] at b
    obtain ⟨u,v⟩ := ih b
    obtain ⟨_,_,_,c,d⟩ := join (press (keys f)) (tape fs) (fun _ => false) x
    rw [tape,c,d,a,u,compute]
    exact ⟨rfl,v⟩

theorem started (fs : List Map) (i : State) (z : Nat) :
    legal (prepare fs) (literal i z)=true ∧
    Holds (result (prepare fs) (literal i z)) (compute fs i) := by
  obtain ⟨a,b⟩ := prime i z
  obtain ⟨u,v⟩ := run_ok b fs
  obtain ⟨_,_,_,c,d⟩ := join init (tape fs) (fun _ => false) (literal i z)
  rw [prepare,c,d,a,u]
  exact ⟨rfl,v⟩

/-- From an arbitrary continuation, every instruction keeps the same
    schedule. k instructions move the pair 1056k sites left. -/
theorem cycle (h : Holds x i) (f g : List Map) (p : Rail) :
    let z := start (tape (f++g)) p x
    let y := run z (3040*f.length)
    let j : Int := ↑(1056*g.length : Nat)
    y (j+4)=first (compute f i) ∧ y (j+36)=second (compute f i) := by
  obtain ⟨a,b⟩ := run_ok h f
  dsimp only
  rw [separate,←(shape f).2,part a,start,shift,shift,(shape g).1,
    show ∀ i j : Int,i+j-i=j by intros;omega,show ∀ i j : Int,i+j-i=j by intros;omega]
  exact entry b _

end Rule30.Watched.Control.Motion.Duet.Sync
