import Rule30.CyclicScanHubRelay

/-! After any count of independently controlled reads, extract the
answer into a free western half-line. The output is active low. -/
namespace Rule30.CyclicScan.Hub
open ForwardLoom.Braid
open ForwardLoom.Braid.Relay (Mode live Holds rebuild readGate)
open Routing.Op (LeftEq)
set_option Elab.async false

def prepare : List Step → Row → Row
  | [], c => c
  | p::u, c => load p (prepare u c)

def fold : List Step → Bool → Bool
  | [], d => d
  | p::u, d => fold u (step p d)

def seat (j : Int) (u : List Step) := j-16*↑u.length
def duration (u : List Step) := 29*u.length+4
def terminal (j : Int) (y : Row) := view (Bus.outlet false j y) (j-8)
def plate (j : Int) (u : List Step) (y : Row) :=
  shell j (prepare u (terminal (seat j u) y))

theorem prepare.append (u v : List Step) (c : Row) :
    prepare (u++v) c=prepare u (prepare v c) := by
  induction u with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,prepare,prepare,ih]

theorem fold.append (u v : List Step) (d : Bool) :
    fold (u++v) d=fold v (fold u d) := by
  induction u generalizing d with
  | nil => rfl
  | cons p u ih => rw [List.cons_append,fold,fold,ih]

variable {x c y : Row} {j : Int} {d : Bool} {u v : List Step} {p : Step}

theorem Entry.through (h : Entry x j (shell j (prepare u c)) d) :
    Entry (run x (29*u.length)) (seat j u) (shell (seat j u) c) (fold u d) := by
  induction u generalizing x j d with
  | nil => simpa [run,prepare,seat,fold] using h
  | cons p u ih =>
    rw [prepare] at h
    rw [List.length_cons,show 29*(u.length+1)=29+29*u.length by omega,run_add,fold,
      show seat j (p::u)=seat (j-16) u by unfold seat;rw [List.length_cons];omega]
    exact ih h.next

theorem Entry.suffix (h : Entry x j (plate j (u++v) y) d) :
    Entry (run x (29*u.length)) (seat j u) (plate (seat j u) v y) (fold u d) := by
  rw [plate,prepare.append,show seat j (u++v)=seat (seat j u) v by
    unfold seat;rw [List.length_append];omega] at h
  exact h.through

theorem Entry.inspect (h : Entry x j (plate j (u++p::v) y) d) :
    let s := 29*u.length
    let i := seat j u
    run x s i=fold u d ∧ run x (s+12) (i-5)=fold u d ∧
    run x (s+12) (i-18)=p.2 ∧ run x (s+12) (i-10)=false ∧
    run x (s+29) (i-16)=step p (fold u d) := by
  have q := h.suffix
  rw [plate,prepare] at q
  dsimp only
  rw [run_add,run_add]
  exact ⟨q.2.2,q.cells.1,q.cells.2.1,q.cells.2.2,q.next.2.2⟩

theorem Entry.release (h : Entry x j (shell j (terminal j y)) d)
    (g : y (j-4-1)=false) :
    Entry (run x 4) (j-4) y (!d) := by
  have w (i : Int) (l : i<j-8) : x i=Bus.outlet false j y i := by
    rw [h.1 _ (by omega),shell,if_pos l,terminal,view,show j-8+(i-(j-8))=i by omega]
  obtain ⟨m,r⟩ := Bus.drain (p:=false) h.packet.2 w
  exact ⟨fun _ l => m _ (by omega),(m _ (by omega)).trans g,r⟩

theorem Entry.finish (h : Entry x j (plate j u y) d) (g : y (seat j u-4-1)=false) :
    Entry (run x (duration u)) (seat j u-4) y (!(fold u d)) := by
  rw [duration,run_add]
  exact h.through.release g

end Rule30.CyclicScan.Hub
