import Rule30.WatchBalance

/-!
The timing comparison and the distant computed gate operate on the
same row. On equality the next NAND consumes the delivered data.
Arbitrary ordinary instructions or tests may follow immediately.
-/
namespace Rule30.Watched.Control.Twelve.Cargo

open Store
open Gates (Op result)

def runFrom (d r x : Nat) (cs : List Nat) := Twelve.start (d+2) (r+2) x cs
def answer (d x : Nat) := register (after x (d+2))

theorem offset (x d : Nat) : after x (d+2)=after (move (move x)) d := rfl

variable {x d r : Nat} {g : Op} {a b : Bool}

theorem short (p : present x g a b) (e : d<r) (cs : List Nat) :
    First (runFrom d r x cs) (30*d+60) := by
  rw [show 30*d+60=30*(d+2) by omega]
  exact sooner (odd p) (by omega : d+2<r+2) cs

theorem long (p : present x g a b) (e : r<d) (cs : List Nat) :
    First (runFrom d r x cs) (30*r+61) := by
  rw [show 30*r+61=30*(r+2)+1 by omega]
  exact later (odd p) (by omega : r+2<d+2) cs

theorem arrived (p : present x g a b) (d : Nat) (cs : List Nat) :
    Held (answer d x) (phase (result g a b) d) ∧
    Gap (runFrom d d x cs) (30*d+90) (input cs (answer d x)) := by
  have j := equal (x:=x) (d:=d+2) (q:=phase (result g a b) d)
    ((computed p).after d) (odd p) cs
  rw [show 30*d+90=30*(d+2)+30 by omega]
  exact j

theorem ports (p : present x g a b) (d r : Nat) (cs : List Nat) :
    runFrom d r x cs (33+↑(12*d))=a ∧ runFrom d r x cs (34+↑(12*d))=b := by
  have e := inputs p d
  have u (i : Nat) : runFrom d r x cs (1+↑i)=seed (d+2) x (1+↑i) :=
    (Control.right _ _ i).trans (Twelve.right _ _ i).symm
  rw [show (33:Int)+↑(12*d)=1+↑(32+12*d) by omega,
    show (34:Int)+↑(12*d)=1+↑(33+12*d) by omega,u,u]
  simpa only [show (1:Int)+↑(32+12*d)=33+↑(12*d) by omega,
    show (1:Int)+↑(33+12*d)=34+↑(12*d) by omega] using e

theorem use (p : present x g a b) (d : Nat) (c : Bool) (cs : List Nat) :
    let s := runFrom d d x (packet (.nand c)++cs)
    let v := result g (s (33+↑(12*d))) (s (34+↑(12*d)))
    let t := 30*d+90
    run s t 2=phase v d ∧ run s t (-5)=c ∧
    run s (t+100) 2=(!(run s t 2 && run s t (-5))) ∧
    Gap s (t+100) (input cs (update (.nand c) (answer d x))) := by
  obtain ⟨h,k⟩ := arrived p d (packet (.nand c)++cs)
  obtain ⟨u,v⟩ := apply_instruction (.nand c) cs h rfl
  obtain ⟨i,j⟩ := ports p d d (packet (.nand c)++cs)
  dsimp only
  rw [i,j,(k.trans v).eq,k.eq,data,stored _ h,stored _ u]
  exact ⟨rfl,rfl,rfl,k.trans v⟩

def full (d r x : Nat) (ops : List Instruction) := runFrom d r x (train ops probe)

theorem schedule (p : present x g a b) (d r : Nat) (ops : List Instruction) :
    let s := full d r x ops
    if d<r then First s (30*d+60)
    else if r<d then First s (30*r+61)
    else match verdict ops (phase (result g a b) d) with
      | none => ¬alarm.eventually s
      | some i => First s (30*d+90+(100*i+1)) := by
  dsimp only
  split
  · exact short p ‹_› _
  split
  · exact long p ‹_› _
  have l : d=r := by omega
  subst r
  obtain ⟨u,v⟩ := arrived p d (train ops probe)
  have e := exact_time ops u
  cases k : verdict ops (phase (result g a b) d) <;> rw [k] at e
  · exact mt v.eventual.mp e
  rename_i i
  exact v.completes (n:=100*i+1) e

end Rule30.Watched.Control.Twelve.Cargo
