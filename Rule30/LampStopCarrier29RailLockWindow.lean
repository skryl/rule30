import Rule30.LampStopCarrier29RailLockRigid
import Rule30.LampStopCarrier29RailLockWitness

/-! Finite observations suffice. Compare with a row that continues the input forever.
The actual row need only present the input for ticks 0 through 57. -/
namespace Rule30.LampStop.Carrier29.RailLock
set_option Elab.async false

open Ruler (frame)

def Window (x : Row) (i : Int) :=
  ∀t<58,port x i t=read first t

def Reset (x : Row) (i : Int) (w : Nat) :=
  ∀j<w,frame x 58 (i-1-↑j)=x (i-1-↑j)

def Half (x : Row) (i : Int) := ∀t<29,port x i (t+29)=port x i t

variable {x : Row} {i : Int} {s : Face} {w m d z : Nat}

theorem Seen.window (q : Seen x i first) : Window x i := by
  intro t l
  rw [q.shows,Nat.mod_eq_of_lt l]

theorem Seen.short (q : Seen x i s) (e : Half x i) : Short x i := by
  intro t
  rw [q.shows,q.shows,←Nat.mod_add_mod t 58 29]
  by_cases h : t%58<29
  · have u := e _ h
    rw [q.shows,q.shows] at u
    simpa only [Nat.mod_mod] using u
  have a : t%58-29<29 := by omega
  have u := e _ a
  rw [q.shows,q.shows,Nat.sub_add_cancel (by omega : 29≤t%58),Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : t%58-29<58)] at u
  rw [show t%58+29=t%58-29+58 by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : t%58-29<58)]
  exact u.symm

theorem Seen.full (q : Seen x i s) (e : Reset x i w) : Strip x i w := by
  induction w generalizing i s with
  | zero => exact fun j l => by omega
  | succ w ih =>
    have b : frame x 58 (i-1)=x (i-1) := by simpa using e 0 (by omega)
    rw [q.predicts (by decide)] at b
    have c := q.opening ((close s (x (i-1))).mpr b)
    have r : Reset x (i-1) w := by
      intro j l
      rw [show i-1-1-↑j=i-1-↑(j+1:Nat) by omega]
      exact e _ (by omega)
    have v := ih (q.output c) r
    intro j l
    cases j with
    | zero => simpa using c
    | succ j =>
      rw [show i-1-↑(j+1:Nat)=i-1-1-↑j by omega]
      exact v _ (by omega)

theorem Strip.reset (e : Strip x i w) : Reset x i w := by
  intro j l
  simpa only [Nat.zero_add,Ruler.origin] using e j l 0

theorem Seen.endPort (q : Seen x i s) (c : Strip x i w) :
    ∃s',Seen x (i-↑w) s' := by
  induction w generalizing i s with
  | zero => exact ⟨s,by simpa⟩
  | succ w ih =>
    rw [show i-↑(w+1:Nat)=i-1-↑w by omega]
    exact ih (q.output c.first) c.tail

def copy (x : Row) (i : Int) : Row := fun j =>
  if j<0 then x (i+j) else Wave.row j

theorem copySeen (x : Row) (i : Int) : Seen (copy x i) 0 first := by
  have h : ∀j≥0,copy x i j=Wave.row j := fun j l => if_neg (by omega)
  refine ⟨Wave.realized.bound,?_⟩
  intro t
  rw [←Wave.realized.shows,port,port,Ruler.same h t _ (by omega),Ruler.same h t _ (by omega)]

theorem copied (x : Row) (i : Int) (m : Nat) :
    copy x i (0-1-↑m)=x (i-1-↑m) := by
  rw [copy,if_pos (by omega),show i+(0-1-↑m)=i-1-↑m by omega]

theorem advanceColumn {y : Row} {k : Int}
    (b : x (i-1)=y (k-1)) (q : ∀t<58,port x i t=port y k t) (t : Nat) (l : t≤58) :
    frame x t (i-1)=frame y t (k-1) := by
  induction t with
  | zero => simpa only [Ruler.origin] using b
  | succ t ih => rw [update,update,ih (by omega),q _ (by omega)]

theorem copyAt (x : Row) (i : Int) (m : Nat) :
    x (i-↑m-1)=copy x i (0-↑m-1) := by
  rw [show i-↑m-1=i-1-↑m by omega,show (0:Int)-↑m-1=0-1-↑m by omega,copied]

theorem Window.edges (q : Window x i) (m : Nat) :
    ∀t<58,port x (i-↑m) t=port (copy x i) (0-↑m) t := by
  induction m with
  | zero =>
    intro t l
    simpa using (q t l).trans ((copySeen x i).window t l).symm
  | succ m ih =>
    intro t l
    have b := congrArg Prod.fst (ih t l)
    simp only [port,show i-↑(m+1:Nat)=i-↑m-1 by omega,
      show (0:Int)-↑(m+1:Nat)=0-↑m-1 by omega,Int.sub_add_cancel] at b ⊢
    rw [advanceColumn (copyAt x i m) ih t (by omega),b]

theorem Window.lift (q : Window x i) (e : Reset x i w) : Strip (copy x i) 0 w := by
  apply (copySeen _ _).full
  intro j l
  rw [copied,←e j l,show (0:Int)-1-↑j=0-↑j-1 by omega,
    show i-1-↑j=i-↑j-1 by omega,advanceColumn (copyAt x i j) (q.edges j) 58 (by decide)]

end Rule30.LampStop.Carrier29.RailLock
