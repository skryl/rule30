import Rule30.RingReleaseSweep

/-!
The finite word at release is exactly the first scan of a sparse
raw word. Its last first-scan carry is cold. A hypothetical different
release word changes only the computed bit at the specified offset.
-/
namespace Rule30.RingRelease.Sweep
open RingScan Carry
open Link (Pair walk inbox waiting supplied Block)
set_option Elab.async false
set_option maxHeartbeats 1200000

def emitted (d : Nat) (s : Op) := scan (tape (raw d s))
def delta (d : Nat) (e : Bool) (i : Nat) := if i=tap d then e else false
def cell (d : Nat) (s : Op) (e : Bool) : Word :=
  List.ofFn (fun i : Fin (count d) => emitted d s i.val ^^ delta d e i.val)
def width (d : Nat) := 8*d+25

theorem cell_length (d : Nat) (s : Op) (e : Bool) : (cell d s e).length=count d :=
  List.length_ofFn

theorem measure (d : Nat) (s : Op) (e : Bool) :
    span (d+1) (cell d s e)=width d := by
  rw [span,cell_length,count,tap,width];omega

theorem installed (d : Nat) (s : Op) : Block (tape (raw d s)) 0 (raw d s) := by
  intro i _;rw [Nat.zero_add]

theorem prepare (d : Nat) (s : Op) :
    state (tape (raw d s)) (tap d)=digit (!s.bit) ∧ tape (raw d s) (tap d)=true := by
  obtain ⟨a,_⟩ := Link.split (installed d s)
  obtain ⟨h,k⟩ := Link.split a
  rw [lead_length,Nat.zero_add] at k
  have p := Link.walkAt h (y:=emitted d s) (fun _ _ => rfl)
  rw [lead_length,Nat.zero_add,show Link.pair _ _ 0=inbox false by rfl,leading] at p
  exact ⟨congrArg Prod.fst p,k 0 (by simp)⟩

theorem written (d : Nat) (s : Op) : emitted d s (tap d)=s.bit := by
  rw [emitted,scan,state,(prepare d s).1,(prepare d s).2,Link.write,Link.value]

theorem ends (d : Nat) (s : Op) (i : Nat) (l : count d≤i) :
    emitted d s i=false := by
  have p := Link.walkAt (installed d s) (y:=emitted d s) (fun _ _ => rfl)
  rw [raw_length,Nat.zero_add,show Link.pair _ _ 0=inbox false by rfl,word] at p
  have h : state (tape (raw d s)) (count d)=digit false := congrArg Prod.fst p
  have g := waitZero _ _ _ h (i+1-count d) (by
    intro j _
    rw [tape,List.getElem?_eq_none (by rw [raw_length];omega)];rfl)
  rw [Nat.add_sub_of_le (by omega)] at g
  rw [emitted,scan,g];rfl

theorem literal (d : Nat) (s : Op) (e : Bool) (i : Nat) :
    tape (cell d s e) i=(emitted d s i ^^ delta d e i) := by
  by_cases l : i<count d
  · rw [tape,List.getElem?_eq_getElem (by rw [cell_length];exact l)]
    unfold cell; simp only [List.getElem_ofFn,Option.getD_some]
  rw [tape,List.getElem?_eq_none (by rw [cell_length];omega),ends _ _ _ (by omega),
    delta,if_neg (by unfold count at l;omega)]
  rfl

theorem invert (d : Nat) (s : Op) : push (tape (cell d s false))=tape (raw d s) := by
  have p : tape (cell d s false)=scan (tape (raw d s)) := by
    funext i;rw [literal];simp [delta,emitted]
  rw [p,RingScan.invert]

theorem physical (d : Nat) (s : Op) :
    steps (tape (cell d s false)) (d+1)=steps (tape (raw d s)) d := by
  rw [Nat.add_comm d,steps_add]
  exact congrArg (fun x => steps x d) (invert d s)

end Rule30.RingRelease.Sweep
