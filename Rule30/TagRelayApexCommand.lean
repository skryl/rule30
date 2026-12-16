import Rule30.TagRelayApexSupport

/-! A command returns to the same phase alphabet at the same
position. Its western tape can release any next command. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase)

structure Command where
  cost : Nat
  positive : 0<cost
  state : Nibble → Nibble
  tape : Row → Row
  send : ∀{x y : Row} {i : Nibble}, Ready x (tape y) i →
    Ready (run x cost) y (state i)
  same : ∀{x y : Row} {j : Int}, j<0 →
    (∀r : Int,j+↑cost≤r → r<0 → x r=y r) → tape x j=tape y j

def Finish.command (f : Finish) (k : Nat) : Command where
  cost := period k
  positive := by unfold period;omega
  state i := phase (f.state i) k
  tape := f.issue k
  send := f.returned
  same := f.same k

def command (k : Nat) : Command where
  cost := period k
  positive := by unfold period;omega
  state := turn k
  tape := issue k
  send := returned
  same := issue_same k

namespace Sequence

def size : List Command → Nat
  | [] => 0
  | c::cs => c.cost+size cs

def eval : List Command → Nibble → Nibble
  | [],i => i
  | c::cs,i => eval cs (c.state i)

def lay : List Command → Row → Row
  | [],y => y
  | c::cs,y => c.tape (lay cs y)

variable {x y : Row} {i : Nibble} {j : Int}

theorem send {cs : List Command} (g : Ready x (lay cs y) i) :
    Ready (run x (size cs)) y (eval cs i) := by
  induction cs generalizing x i with
  | nil => exact g
  | cons c cs ih =>
    rw [size,run_add,eval]
    exact ih (c.send g)

theorem same (cs : List Command) (l : j<0)
    (h : ∀r : Int,j+↑(size cs)≤r → r<0 → x r=y r) :
    lay cs x j=lay cs y j := by
  induction cs generalizing j with
  | nil => exact h j (by rw [size];omega) l
  | cons c cs ih =>
    rw [lay,lay]
    apply c.same l
    intro t a b
    exact ih b (fun r u v => h r (by rw [size];omega) v)

theorem size_append (us vs : List Command) : size (us++vs)=size us+size vs := by
  induction us with
  | nil => simp [size]
  | cons u us ih => simp [size,ih,Nat.add_assoc]

theorem eval_append (us vs : List Command) (i : Nibble) :
    eval (us++vs) i=eval vs (eval us i) := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih => rw [List.cons_append,eval,eval,ih]

theorem lay_append (us vs : List Command) (y : Row) :
    lay (us++vs) y=lay us (lay vs y) := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.cons_append,lay,lay,ih]

theorem size_map (ks : List Nat) : size (ks.map command)=duration ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,size,ih,duration_cons]
    rfl

theorem eval_map (ks : List Nat) (i : Nibble) : eval (ks.map command) i=action ks i := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,eval,ih]
    rfl

theorem perform {ks : List Nat} (g : Ready x (lay (ks.map command) y) i) :
    Ready (run x (duration ks)) y (action ks i) := by
  have c := send g
  rwa [size_map,eval_map] at c

def group (cs : List Command) (l : 0<size cs) : Command where
  cost := size cs
  positive := l
  state := eval cs
  tape := lay cs
  send := send
  same := same cs

def program (ks : List Nat) (l : 0<duration ks) : Command where
  cost := duration ks
  positive := l
  state := action ks
  tape := lay (ks.map command)
  send := perform
  same := by
    intro x y j a b
    exact same _ a (by rwa [size_map])

end Sequence
end Rule30.TagRelay.Apex
