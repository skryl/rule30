import Rule30.QueueVetoClashWrites

/-! The row retains both operands independently. Distinct inputs
of the same width give distinct initial configurations even when
they agree on every comparison result. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192
open Compare (prepare advance)
open Rotor.Front.Pair.Compass

def flatten (ps : Pairs) : Word := ps.flatMap fun p => [p.1,p.2]
def decode : Word → Pairs
  | a::b::w => (a,b)::decode w
  | _ => []
def encode (k : Nat) := Board.encode (fun x => board (decode x) k)
def row (ps : Pairs) (k : Nat) := (encode k).row (flatten ps)

theorem original (ps : Pairs) : decode (flatten ps)=ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [flatten,List.flatMap_cons]
    change (p.1,p.2)::decode (flatten ps)=_
    rw [ih]

theorem encoded (ps : Pairs) (k : Nat) : row ps k=(board ps k).row := by
  rw [row,encode,Board.encoded]
  rw [original]

theorem determines {x y z : Row} {j : Int} {e f : Bool} {ps qs : Pairs}
    (h : ps.length=qs.length)
    (a : CyclicScan.Vote.Ready x j (prepare j ps y) e)
    (b : CyclicScan.Vote.Ready x j (prepare j qs z) f)
    (r : y (j-29*↑ps.length-1)=false)
    (s : z (j-29*↑qs.length-1)=false) : ps=qs := by
  induction ps generalizing x j e f qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      obtain ⟨g,t⟩ := p
      obtain ⟨d,m⟩ := q
      rw [prepare] at a b
      have u := Compare.pins a
      have v := Compare.pins b
      have g0 : g=d := u.1.symm.trans v.1
      have t0 : t=m := by
        have := u.2.2.2.1.symm.trans v.2.2.2.1
        simpa using this
      rw [List.length_cons,show j-29*↑(ps.length+1)-1=j-29-29*↑ps.length-1 by omega] at r
      rw [List.length_cons,show j-29*↑(qs.length+1)-1=j-29-29*↑qs.length-1 by omega] at s
      have w := ih (Nat.succ.inj h) (advance a (Compare.prepare.reserve _ _ _ r))
        (advance b (Compare.prepare.reserve _ _ _ s)) r s
      rw [w,g0,t0]

theorem sync {ps qs : Pairs} (l : ps.length=qs.length) (k : Nat) :
    (board ps k).opening=(board qs k).opening ∧
    (board ps k).shift=(board qs k).shift ∧
    (board ps k).due=(board qs k).due ∧
    (board ps k).cells=(board qs k).cells := by
  simp only [Board.opening,Board.due,Board.cells,Board.crown,Board.shift,Board.links,
    Board.station,Board.trigger,Board.land,Board.cut,Board.flight,Board.half,
    Board.release,Board.resolve,Board.unit,Board.scale,Board.size,Board.n,
    board,l,and_self]

theorem distinguish {ps qs : Pairs} (l : ps.length=qs.length) (k : Nat)
    (h : row ps k=row qs k) : ps=qs := by
  obtain ⟨g,u,_⟩ := sync l k
  rw [encoded,encoded,Board.row,Board.row,u] at h
  have p : (board ps k).line=(board qs k).line := by
    funext i
    have a := congrFun h (i-(board qs k).shift)
    rw [Copper.place,Copper.place,show (board qs k).shift+(i-(board qs k).shift)=i by omega] at a
    exact a
  have q : (board ps k).scanned=(board qs k).scanned := by rw [Board.scanned,Board.scanned,g,p]
  have d : Compare.edge (board ps k).n=Compare.edge (board qs k).n := congrArg _ l
  have a := (board ps k).startPins
  rw [q,d,Board.pins,d] at a
  refine determines l a (board qs k).startPins ?_ ?_
  · rw [←d]
    exact CyclicScan.Duet.low _ _ _
  exact CyclicScan.Duet.low _ _ _

end Rule30.QueueVeto.Clash
