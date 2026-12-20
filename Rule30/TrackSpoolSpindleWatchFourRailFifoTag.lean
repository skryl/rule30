import Rule30.TrackSpoolSpindleWatchFourRailFifoLoop

/-!
Cyclic tag steps on exactly the source trajectories that stay
within the two-bit capacity. Once empty, the physical tape stays
empty. The dormant phase clock continues without changing it.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
open StripPlan.Ring (field Regular)
set_option maxRecDepth 7000
set_option maxHeartbeats 7500000

abbrev Word := List Bool
def encode : Word → Q
  | [] => 0
  | [false] => 1
  | [true] => 2
  | false::false::_ => 3
  | false::true::_ => 4
  | true::false::_ => 5
  | true::true::_ => 6

def consume (a : Word) : Word → Word
  | [] => []
  | false::v => v
  | true::v => v++a
def tag (a : Word) : Map := fun q => encode (consume a (tape q))
def index (p : CTS.Program) (n : Nat) : Fin p.size := ⟨n%p.size,Nat.mod_lt _ p.positive⟩
def clock (p : CTS.Program) : Schedule := fun n => tag (p.rules (index p n))
def source (p : CTS.Program) (u : Word) := iterateSource CTS.next (CTS.initial p u)
def Fits (p : CTS.Program) (u : Word) (n : Nat) :=
  ∀k,k≤n → (source p u k).tape.length≤2
def row (p : CTS.Program) (u : Word) := seed (clock p) (encode u)
def date (p : CTS.Program) := elapsed (clock p) 0
def baseAt (p : CTS.Program) (n : Nat) : Int := 0-↑(drift (clock p) 0 n)
def empty (x : Row) (j : Int) := x (j+9)=false ∧ x (j+14)=false

theorem decodeWord {u : Word} (h : u.length≤2) : tape (encode u)=u := by
  cases u with
  | nil => rfl
  | cons b u =>
    cases u with
    | nil => cases b <;> rfl
    | cons c v =>
      have d : v=[] := by
        rw [List.length_cons,List.length_cons] at h
        exact List.length_eq_zero_iff.mp (by omega)
      subst v
      cases b <;> cases c <;> rfl

theorem inverse : ∀q : Q,encode (tape q)=q := by decide

variable {p : CTS.Program} {u : Word} {n : Nat}

theorem successor (s : CTS.Config p) (k : Nat) :
    iterateSource CTS.next s (k+1)=CTS.next (iterateSource CTS.next s k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (CTS.next s)

theorem sourceStep (p : CTS.Program) (u : Word) (n : Nat) :
    source p u (n+1)=CTS.next (source p u n) := successor _ _

theorem matchStep (s : CTS.Config p) (h : s.tape≠[] → s.phase=index p n) :
    consume (p.rules (index p n)) s.tape=(CTS.next s).tape ∧
    ((CTS.next s).tape≠[] → (CTS.next s).phase=index p (n+1)) := by
  rcases s with ⟨i,v⟩
  cases v with
  | nil => exact ⟨rfl,fun l => False.elim (l rfl)⟩
  | cons b v =>
    have a : i=index p n := h (by simp)
    subst i
    refine ⟨by cases b <;> rfl,?_⟩
    intro _
    apply Fin.ext
    exact Nat.mod_add_mod n p.size 1

theorem matchSource (h : Fits p u n) :
    let s := source p u n
    stateAt (clock p) 0 (encode u) n=encode s.tape ∧
    (s.tape≠[] → s.phase=index p n) := by
  induction n with
  | zero =>
    refine ⟨rfl,fun _ => ?_⟩
    apply Fin.ext
    exact (Nat.zero_mod p.size).symm
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun k l => h k (by omega))
    obtain ⟨g,f⟩ := matchStep (source p u n) b
    dsimp only
    rw [sourceStep]
    refine ⟨?_,f⟩
    rw [stateAt,a,Nat.zero_add,clock,tag,decodeWord (h _ (by omega)),g]

theorem physical (h : Fits p u n) :
    let z := frame (row p u) (date p n)
    let j := baseAt p n
    let s := source p u n
    Active z j (clock p) n (encode s.tape) ∧
    z (j+9)=(s.tape[0]?.getD false) ∧ z (j+13)=(s.tape[1]?.getD false) ∧
    (z (j+12)=false ↔ s.tape.length=2) ∧
    (empty z j ↔ CTS.halted s) ∧ (s.tape≠[] → s.phase=index p n) := by
  obtain ⟨f,v⟩ := matchSource h
  have a := forever (clock p) (encode u) n
  rw [Nat.zero_add,f] at a
  obtain ⟨x,y,z,w⟩ := a.1.read
  rw [decodeWord (h n (Nat.le_refl _))] at x y z w
  exact ⟨a,x,y,z,w,v⟩

theorem background (p : CTS.Program) :
    ∃m d,0<d ∧ ∀u i,m≤i → row p u (-1-↑(i+d:Nat))=row p u (-1-↑(i:Nat)) := by
  have g : Regular (clock p) := by
    refine ⟨0,p.size,p.positive,?_⟩
    intro i _
    have a : index p (i+p.size)=index p i := Fin.ext (Nat.add_mod_right i p.size)
    rw [clock,clock,a]
  obtain ⟨m,d,l,w⟩ := period g
  refine ⟨m,d,l,?_⟩
  intro u i z
  rw [row,seed,seed,if_pos (by omega),if_pos (by omega),
    show (-1-(-1-↑(i+d:Nat):Int)).toNat=i+d by omega,
    show (-1-(-1-↑(i:Nat):Int)).toNat=i by omega]
  exact w i z

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
