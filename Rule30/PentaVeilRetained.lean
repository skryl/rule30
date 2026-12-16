import Rule30.PentaVeilPast

/-! All writes through a singleton use ranks at most that of the
singleton. Equal rays up through that rank preserve the adaptive
reader including every mask lookup and every computed opening. -/
namespace Rule30.Penta.Veil.Past
open Rotor.Front.Pair.Compass.Queue (Panel)
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
variable (q : Panel) (s k r : Nat)

variable {q : Panel} {s k i j t : Nat} {x y : Row} {d : Bool}

def Retains (q : Panel) (x y : Row) (k : Nat) :=
  ∀j≤k,∀u,q.after y u (q.tap (rank j))=q.after x u (q.tap (rank j))

theorem Retains.head (e : Retains q x y k) (l : cursor t≤k) :
    Veil.head q y t=Veil.head q x t := e _ l _

theorem Retains.write (e : Retains q x y k) (p : CTS.Program) (l : cursor t≤k) :
    Veil.write p q y t=Veil.write p q x t := by
  rw [Veil.write,Veil.write,e.head l]

theorem Retains.key (e : Retains q x y k) (m n L i : Nat) (l : n+i≤k) :
    keyAt q y m n L i=keyAt q x m n L i := e _ l _

theorem Retains.step (e : Retains q x y k) (p : CTS.Program) (l : cursor t≤k)
    (g : width t+(Veil.write p q x t).length≤k+1) :
    advance p q y t=advance p q x t := by
  simp only [advance,e.write p l]
  have b := agrees (M:=keyAt q y (origin t) (width t) (Veil.write p q x t).length)
    (N:=keyAt q x (origin t) (width t) (Veil.write p q x t).length) (Veil.write p q x t)
    (fun n h => e.key _ _ _ n (by omega))
  rw [b]

variable {p : CTS.Program} {w : List Bool}

theorem total (l : i≤k) : i+(line p w i).length≤k+(line p w k).length := by
  induction k with
  | zero => simp [show i=0 by omega]
  | succ k ih =>
    by_cases e : i=k+1
    · simp [e]
    apply Nat.le_trans (ih (by omega))
    cases h : line p w k with
    | nil => simp;omega
    | cons b v => rw [update p w k b v h,List.length_cons,List.length_append];omega

theorem reached (h : line p w k=[d]) (l : i≤k) : line p w i≠[] := by
  rcases Nat.eq_or_lt_of_le l with rfl|a
  · simp [h]
  exact earlier_live p w k (by simp [h]) _ a

def slotTime (p : CTS.Program) (q : Panel) (w : List Bool) (s i : Nat) :=
  opening p q (q.stream s) w.length i

theorem bounds (known : Loaded q w s) (h : line p w k=[d]) (l : i<k) :
    let t := slotTime p q w s i
    cursor t=i ∧ width t+(write p q (q.stream s) t).length≤k+1 := by
  have v := reached h (Nat.le_of_lt l)
  obtain ⟨a,b,_,_⟩ := layout p q w known i (earlier_live p w i v)
  have f := read_phase p q w known i v
  obtain ⟨c,z,r⟩ := List.exists_cons_of_ne_nil v
  have g := total (p:=p) (w:=w) (show i+1≤k by omega)
  rw [update p w i c z r,List.length_append,h,List.length_cons,List.length_nil] at g
  dsimp only [slotTime]
  refine ⟨a,?_⟩
  rw [write,a,b,f,r,List.length_cons]
  change i+(z.length+1)+(issue p i c).length≤_
  omega

theorem openings (known : Loaded q w s) (h : line p w k=[d])
    (e : Retains q (q.stream s) y k) (l : i≤k) :
    opening p q y w.length i=slotTime p q w s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := bounds known h (show i<k by omega)
    rw [opening,ih (by omega),e.step p (by rw [g.1];omega) g.2]
    rfl

theorem liveRead (known : Loaded q w s) (h : line p w k=[d])
    (e : Retains q (q.stream s) y k) (l : i≤k) :
    head q y (opening p q y w.length i)=(line p w i).head?.getD false := by
  have v := reached h l
  have a := (layout p q w known i (earlier_live p w i v)).1
  rw [openings known h e l,slotTime,e.head (by rw [a];exact l)]
  exact read_phase p q w known i v

end Rule30.Penta.Veil.Past
