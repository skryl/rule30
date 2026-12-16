import Rule30.DoubleRelayBobbinTrackHeddleTrioDriveLoad

/-! All raw ticks, exact tags, regenerated writes and causal contact. The nine-site decoder reconstructs the occupied FIFO and the actual write without a 696-state cursor. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

namespace Drive
variable {d : Deck}
open Priority (Data Live turn)

theorem increasing {i j : Nat} (h : i<j) : date i<date j := by
  unfold date; repeat' first | omega | split

theorem every (h : Runs d x) (t : Nat) (q : Snapshot) :
    scan (run x t)=some q ↔ ∃k,t=date k ∧ q=receipt k (machine d x k) := by
  constructor
  · intro a
    have d0 : ∃k,t=date k := by
      obtain ⟨p,r,_⟩ := markers h.ready t
      have s := marker h.ready t
      by_cases u : phase (run x t)=6
      · have := p.mp u
        exact ⟨3*(t/11),by unfold date;split <;> omega⟩
      by_cases v : phase (run x t)=11
      · have := r.mp v
        exact ⟨3*(t/11)+1,by unfold date;split <;> first | omega | split <;> omega⟩
      by_cases w : phase (run x t)=12
      · have := s.mp w
        exact ⟨3*(t/11)+2,by unfold date;split <;> first | omega | split <;> omega⟩
      simp [scan,u,v,w] at a
    obtain ⟨k,rfl⟩ := d0
    exact ⟨k,rfl,Option.some.inj (a.symm.trans (read h k))⟩
  rintro ⟨k,rfl,rfl⟩
  exact read h k

def raw (x : Row) (k : Nat) :=
  run x (date k) (if k%3=0 then 2 else if k%3=1 then 0 else 1)

theorem heads (h : Runs d x) (k : Nat) :
    (machine d x k).tape.head?=some (raw x k) := by
  obtain ⟨n,rfl|rfl|rfl⟩ := split k
  · rw [startAt h,raw,if_pos (by omega),show date (3*n)=11*n by unfold date;split <;> omega]
    rfl
  · rw [(checkpoints h n).1,raw,if_neg (by omega),if_pos (by omega),
      show date (3*n+1)=11*n+3 by unfold date;split <;> first | omega | split <;> omega,
      run_add,(h.pins n).a]
    cases beginBit x n <;> rfl
  rw [(checkpoints h n).2,raw,if_neg (by omega),if_neg (by omega),
    show date (3*n+2)=11*n+5 by unfold date;split <;> first | omega | split <;> omega,
    run_add,(h.pins n).d1]
  unfold beginBit;cases run x (11*n) 2 <;> rfl

theorem transfer (h : Runs d x) (n : Nat) :
    beginBit x (n+1)=(beginBit x n || liveBit x n) := by
  have p := h.pins n
  rw [beginBit,beginBit,Nat.mul_succ,run_add,p.later,liveBit,run_add]
  cases e : run x (11*n) 2 with
  | true => rfl
  | false => rw [p.write e]

theorem queue (h : Runs d x) (n : Nat) :
    let y := run x (11*n)
    let z := run x (11*(n+1))
    (if y 2 then [y 0,y 1] else []) ++ [run y 3 0] ++
      (if run y 5 1 then [run y 5 3,run y 5 0] else []) =
      [run y 5 1,z 2,z 1] := by
  have p := h.pins n
  have q : run x (11*(n+1)) 2=(run x (11*n) 2 || run (run x (11*n)) 5 3) := by
    have v := transfer h n
    rwa [beginBit,beginBit,liveBit,run_add x (11*n) 5] at v
  dsimp only
  rw [p.d1,p.d0,p.a,p.second,(h.ready.returning n).2.2.1,q,(h.pins (n+1)).second]
  cases run x (11*n) 2 <;> rfl

variable (east : Row) (v : Data)
theorem start :
    machine (deck v) (Priority.board east v) 0=CTS.initial (deck v).table [false,true] := by
  have e : Priority.board east v 2=false := Priority.early east v (t:=0) (by decide)
  rw [machine,e];rfl

theorem activeWrite (j : Fin 4) (l : Live v j) :
    let x := Priority.board east v
    scan (run x (11*turn j+5))=some ⟨2,[true],[!v j,true]⟩ ∧
      raw x (3*(turn j+1))=(!v j) := by
  intro x
  have p := (runAll east v).pins (turn j)
  have a : run x (11*turn j) 2=false := (Priority.contact east v j l).1
  have c := (marker (Priority.ready east v) (11*turn j+5)).mpr (by omega)
  constructor
  · have u : run x (11*turn j+5) 3=(!v j) := switch east v j l
    change phase (run x (11*turn j+5))=12 at c
    simp only [scan,c,if_false,if_true,show ¬12=6 by decide,show ¬12=11 by decide,u]
    rw [run_add]
    change run (Priority.board east v) (11*turn j) 2=false at a
    unfold x
    rw [p.d1,a,p.d0]
    rfl
  rw [raw,if_pos (by omega),
    show date (3*(turn j+1))=11*(turn j+1) by unfold date;split <;> omega]
  exact Priority.test east l

end Drive

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
