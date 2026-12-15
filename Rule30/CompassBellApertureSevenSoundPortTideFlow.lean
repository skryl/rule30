import Rule30.CompassBellApertureSevenSoundPortTideStep

/-!
The first high selected bit is the second bit of the first generated
flag. Its position in the stream is the complete length already
written, plus the constant startup tape.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (Tape Cell plain)

variable (p : Plan.Target) (w : Word)

def tape (t : Nat) := (Siren.after (start p w) t).tape
def Active (i : Nat) := (tape p w (Tide.command i)).head?=some true
def ActiveAt (i : Nat) := Active p w (p.prog.size+i)
def original (i : Nat) := Siren.after (CTS.initial p.prog w) i
def First (i : Nat) := Siren.First p (CTS.initial p.prog w) i
def receipt (i : Nat) (v : Word) := p.prog.size+i+1+v.length

theorem idle {i : Nat} (l : i<p.prog.size) : ¬Active p w i := by
  have g : Tide.command i<build p := by have := last p;have := bootAddress p;unfold Tide.command;omega
  rw [Active,tape,start,waiting p w _ (by omega),
    show build p-Tide.command i=build p-Tide.command i-1+1 by omega,List.replicate_succ,
    List.cons_append]
  simp [Seal.state]

theorem selected (i : Nat) : Tide.command (p.prog.size+i)=offset p i+1 := by
  unfold Tide.command offset;omega

theorem packets (i : Nat) :
    ∃j u,Siren.after (start p w) (offset p i)=packet p w j u := by
  induction i with
  | zero => exact ⟨0,plain w,boot p w⟩
  | succ i ih =>
    obtain ⟨j,u,h⟩ := ih
    rw [show offset p (i+1)=offset p i+60 by unfold offset;omega,Siren.add,h]
    cases u with
    | nil => exact ⟨j,[],Siren.freeze (by rfl) _⟩
    | cons a u => exact ⟨_,_,cycle ..⟩

theorem form (i : Nat) (a : tape p w (Tide.command i)≠[]) :
    ∃b v,tape p w (Tide.command i)=header b++v := by
  by_cases z : i<p.prog.size
  · have g : 46≤build p-Tide.command i := by have := last p;have := bootAddress p;unfold Tide.command;omega
    refine ⟨false,List.replicate (build p-Tide.command i-46) false++[true,false,true],?_⟩
    rw [tape,start,waiting p w _ (by omega),show header false=List.replicate 46 false from rfl,
      ←List.append_assoc,List.replicate_append_replicate,Nat.add_sub_of_le g]
    rfl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  obtain ⟨j,u,h⟩ := packets p w m
  rw [tape,selected,Siren.add,h] at a ⊢
  cases u with
  | nil =>
    rw [Siren.freeze (by rfl)] at a
    exact False.elim (a rfl)
  | cons b u =>
    cases b with
    | none => exact ⟨true,render u,by rw [lit];rfl⟩
    | some b => exact ⟨false,b::(rest b++render u),by rw [quietOp];rfl⟩

theorem signal (i : Nat) (a : Active p w i) :
    ∃v,tape p w (Tide.command i)=header true++v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt fun g=>idle p w g a)
  obtain ⟨j,u,h⟩ := packets p w m
  rw [Active,tape,selected,Siren.add,h,high] at a
  obtain ⟨v,rfl⟩ := a
  exact ⟨render v,by rw [tape,selected,Siren.add,h,lit];rfl⟩

theorem ordinaryRun (n : Nat) (d : ∀i<n,¬p.marked (original p w i)) :
    ∃j v,original p w n=Seal.state p j v ∧
      Siren.after (start p w) (offset p n)=packet p w j (plain v) := by
  induction n with
  | zero => exact ⟨0,w,Seal.begin _ _,boot p w⟩
  | succ n ih =>
    obtain ⟨j,v,a,b⟩ := ih (fun i l=>d _ (by omega))
    have g := d n (by omega)
    rw [a] at g
    rw [show offset p (n+1)=offset p n+60 by unfold offset;omega,Siren.add _ (offset p n),b,
      show original p w (n+1)=CTS.next (original p w n) from Siren.add _ n 1,a]
    cases v with
    | nil => exact ⟨j,[],by rfl,Siren.freeze (by rfl) _⟩
    | cons b v => exact ⟨_,_,Seal.consume ..,unmarked p w _ _ _ g⟩

theorem prior (m : Nat) (a : ActiveAt p w m) :
    ∃i<m,p.marked (original p w i) := by
  apply Classical.byContradiction
  intro e
  obtain ⟨j,v,_,h⟩ := ordinaryRun p w m (fun i l g=>e ⟨i,l,g⟩)
  rw [ActiveAt,Active,tape,selected,Siren.add,h,high] at a
  cases v <;> simp [plain] at a

theorem generated {i : Nat} (h : First p w i) :
    ∃ j v, original p w i=Seal.state p j (true::v) ∧
      Siren.after (start p w) (offset p i)=packet p w j (some true::plain v) ∧
      Bell.emit (source p w) (60*j+47) true=flag ∧
      tape p w (offset p i+48)=rest true++(serial v++flag) ∧
      Siren.after (start p w) (offset p (i+1))=packet p w (j+1) (plain v++[none]) := by
  obtain ⟨j,v,g,a⟩ := ordinaryRun p w i h.2
  have s : p.marked (original p w i) := h.1
  rw [g] at s
  have f : v.head?=some true := s.2
  cases v with
  | nil => contradiction
  | cons b v =>
    obtain rfl := Option.some.inj f
    change Siren.after (start p w) (offset p i)=packet p w j (some true::plain v) at a
    refine ⟨j,v,g,a,?_,?_,?_⟩
    · rw [emit,Siren.signal s];rfl
    · rw [tape,Siren.add,a,sent,Siren.signal s,join];rfl
    rw [show offset p (i+1)=offset p i+60 by unfold offset;omega,Siren.add,a,cycle,
      Siren.write,Siren.signal s]

theorem waitQuiet (j : Nat) (v : Word) (u : Tape) {k : Nat} (l : k<v.length) :
    (Siren.after (packet p w j (plain v++u)) (60*k+1)).tape.head?≠some true := by
  induction k generalizing j v u with
  | zero =>
    cases v with
    | nil => contradiction
    | cons b v =>
      rw [show 60*0+1=1 by decide,Ne,high]
      simp [plain]
  | succ k ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      change (Siren.after (packet p w j (some b::(plain v++u))) (60*(k+1)+1)).tape.head?≠_
      rw [show 60*(k+1)+1=60+(60*k+1) by omega,Siren.add,cycle,List.append_assoc]
      exact ih _ _ _ (by rw [List.length_cons] at l;omega)

theorem firstReceipt {i j : Nat} {v : Word} (h : First p w i)
    (a : Siren.after (start p w) (offset p (i+1))=packet p w j (plain v++[none])) :
    Active p w (receipt p i v) ∧ ∀r<receipt p i v,¬Active p w r := by
  constructor
  · obtain ⟨z,d⟩ := pass p w j (plain v) [none]
    rw [show (plain v).length=v.length by simp [plain]] at d
    rw [Active,tape,show Tide.command (receipt p i v)=offset p (i+1)+60*v.length+1 by
      unfold Tide.command receipt offset;omega,Siren.add _ (_+60*v.length),
      Siren.add _ (offset p (i+1)),a,d,high]
    exact ⟨z,rfl⟩
  intro r l b
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt fun g=>idle p w g b)
  by_cases u : m≤i
  · obtain ⟨t,f,g⟩ := prior p w m b
    exact h.2 _ (by omega) g
  rw [Active,tape,show Tide.command (p.prog.size+m)=offset p (i+1)+(60*(m-i-1)+1) by
    unfold Tide.command offset;omega,Siren.add _ (offset p (i+1)),a] at b
  exact waitQuiet p w j v [none] (k:=m-i-1) (by unfold receipt at l;omega) b

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
