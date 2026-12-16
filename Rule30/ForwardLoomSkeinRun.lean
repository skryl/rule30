import Rule30.ForwardLoomSkeinWire

/-! At a fixed physical site, each new value acts as a genuine
input in three subsequent Rule 110 updates. The old answers also
enter as fresh bits of the original Treadle shift. -/
namespace Rule30.ForwardLoom.Skein
open HiddenTile.Holly (Phase data width)
open HiddenTile.Holly.Home.Nine
open Braid.Scan (rule110 step110)

variable {x : Row} {i : Phase}

def sample (x : Row) (n : Nat) := run x (stride*n) 7

theorem Ready.next (g : Ready x i) : Ready (run x stride) (move i) := by
  have h := Aligned.after g 23
  have z : supply loop 23=supply loop 0 := cycle.same
  rw [round,Nat.zero_add,Aligned,z] at h
  exact h

theorem Ready.after (g : Ready x i) (n : Nat) :
    Ready (run x (stride*n)) (walk i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [Nat.mul_succ,run_add,walk]
    exact ih.next

theorem Ready.step (g : Ready x i) (p : Nat) (h : p≤23) :
    Aligned (orbit x p) loop p (slot p i) := by
  have a := Aligned.after g p
  rwa [Nat.zero_add,front _ _ h] at a

theorem Ready.site (g : Ready x i) (p : Nat) (h : p≤23) :
    run x (12287*p) 7=digit (slot p i) := by
  have e : 7<width (slot p i) := (show ∀a : Phase,7<width a by decide) _
  exact ((g.step p h).word 7 e).symm

theorem Ready.pins (g : Ready x i) :
    x 7=digit i ∧ run x 86009 7=digit i ∧
    run x 122870 7=digit i ∧ run x 184305 7=digit i := by
  obtain ⟨a,b,c⟩ := exposed i
  exact ⟨g.site 0 (by decide),(g.site 7 (by decide)).trans a,
    (g.site 10 (by decide)).trans b,(g.site 15 (by decide)).trans c⟩

theorem Ready.read (g : Ready x i) (n : Nat) : sample x n=value i n :=
  (g.after n).pins.1

theorem Ready.gate (g : Ready x i) (n : Nat) :
    sample x (n+4)=rule110 (sample x n) (sample x (n+1)) (sample x (n+2)) := by
  rw [g.read,g.read,g.read,g.read,recurrence]

theorem Ready.feedback {q : Treadle.Four} (g : Ready x (Treadle.station q)) :
    x 7=q.old ∧ Ready (run x stride) (Treadle.station (q.push (x 7))) := by
  have h := g.pins.1.trans (Treadle.entry q).1
  exact ⟨h,by rw [h,←closure];exact g.next⟩

theorem Ready.recur (g : Ready x i) (n : Nat) : sample x (n+8)=sample x n := by
  rw [g.read,g.read,wrapped]

theorem Ready.occurs (g : Ready x i) (n : Nat) :
    Ready (run x (2260808*n)) i := by
  have h := g.after (8*n)
  rwa [lap,show stride*(8*n)=2260808*n by unfold stride;omega] at h

theorem allCases (a b c : Bool) :
    let x := board (seed a b c)
    ∀k : Nat,sample x (8*k)=a ∧ sample x (8*k+1)=b ∧
      sample x (8*k+2)=c ∧ sample x (8*k+4)=rule110 a b c := by
  intro x k
  have h : Ready x (seed a b c) := starts _
  rw [h.gate,h.read,h.read,h.read]
  unfold value
  rw [combine,combine _ _ 2,lap]
  obtain ⟨u,v,w⟩ := allTriples a b c
  unfold value at u v w
  change digit (seed a b c)=a at u
  rw [u,v,w]
  simp

end Rule30.ForwardLoom.Skein
