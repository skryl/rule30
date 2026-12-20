import Rule30.GridRevisitPhaseDelayLatchIdle

/-!
An unclocked first report at physical site −198. The first cell
alone gives the complemented answer once either marker appears.
Every query-free run remains quiet at every station for all time.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
open HiddenFollow HiddenFollow.Phase
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)
open Pair (Bits)

def Report (x : Row) (i : Int) (t : Nat) (d : Bool) :=
  (∀r,r<t → ∀b,¬Mark (run x r) i b) ∧ (∀b,Mark (run x t) i b ↔ b=d) ∧ run x t i=(!d)
def port (n : Nat) : Int := -198-612*↑n
def date (k n : Nat) := tick k n+34
def path (n : Nat) := List.replicate (3+2*n) true

variable {f w : Bits} {k : Nat} {x : Row} {j : Int}

theorem final (d : Bool) (h : State.high.On x j) (r : Unary.Read x j State.high.phase) :
    Track (view x (j-1194)) (start d) d := by
  have g : Has (view x (j-1194)) 0 1194 (HiddenFollow.Phase.body true State.high.phase) := by
    intro i z
    rw [view,Int.zero_add]
    exact (r i z).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) State.high.width State.high.code := by
    intro i z
    rw [view,show j-1194+(0+↑(1194:Nat)+↑i)=j+↑i by omega]
    exact (h i z).symm
  exact verified (g.append u) d

theorem lengths (n : Nat) :
    distance (List.replicate n true)=1194*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,distance,ih,show span true=1194 by rfl]
    omega

theorem steps (n : Nat) :
    elapsed .high (List.replicate (2*n) true)=1776*n ∧
    finish .high (List.replicate (2*n) true)=.high := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,elapsed,
      elapsed,finish,finish,show (State.high.next true).next true=State.high by rfl,ih.1,ih.2,
      show State.high.cost true=879 by rfl,show (State.high.next true).cost true=897 by rfl]
    exact ⟨by omega,rfl⟩

theorem travel (n : Nat) :
    elapsed .low (path n)=2659+1776*n ∧ finish .low (path n)=.high := by
  rw [path,show 3+2*n=2*(n+1)+1 by omega,List.replicate_succ,elapsed,finish,
    show State.low.next true=State.high by rfl,(steps _).1,(steps _).2,
    show State.low.cost true=883 by rfl]
  exact ⟨by omega,rfl⟩

theorem station (h : First f k) (w : Bits) (n : Nat) :
    Report (row f w) (port n) (date k n) (w k) := by
  let v := path (k+n)
  let t := arrival k (w k)+elapsed .low v
  let j : Int := 0-↑(distance v)
  have e : t+start (w k)=date k n := by
    unfold t v date tick time
    rw [(travel _).1]
    unfold arrival start
    cases w k <;> simp <;> omega
  have b : j-675+↑(date k n)=port n := by
    unfold j v path date tick time port
    rw [lengths];omega
  have a := read (board f w) h
  have c : Cold (row f w) 0 24 (v++[true]) := by
    rw [show v=List.replicate (3+2*(k+n)) true by rfl,←List.replicate_succ']
    exact tape _ _ _
  have g := a.go (Path.take c)
  have z := (c.skip.wait g.1).rephase g.2.2
  rw [(travel _).2] at g z
  have f0 : Track (view (frame (row f w) t) (j-1194)) (start (w k)) (w k) :=
    final _ g.2.1 z.1
  have y : Mark (run (row f w) (date k n)) (port n) (w k) := by
    intro r l
    have p := f0.1 r l
    rwa [Tap.plane,←Ruler.add,e,view,frame,show j-1194+(519+↑r)+↑(date k n)=port n+↑r by omega] at p
  have out : run (row f w) (date k n) (port n)=(!(w k)) := by
    have p := y 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at p
    exact p.trans (by cases w k <;> decide)
  refine ⟨?_,?_,out⟩
  · intro u l d q
    by_cases s : u≤t
    · have m := Wheel.Hold.ready 0 (24+u)
      have r := m (3+2*(k+n)+1)
      rw [List.replicate_succ'] at r
      have o : start (w k)≤522 := by cases w k <;> decide
      have p : port n+16<0 := by unfold port;omega
      apply dark (i:=port n-↑u) m (by omega) d
      intro i li
      have a1 := Path.protected_run (i:=port n-↑u+↑i) a c r
        (by change j-1194≤_;omega) (by omega) s
        (by change _<j+_+_;unfold t at e;omega)
      rw [←a1,frame,show port n-↑u+↑i+↑u=port n+↑i by omega]
      exact q i li
    apply f0.2 (u-t) (by omega) d
    intro i li
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega),view,frame,
      show j-1194+(↑(519+(start (w k)-(u-t)):Nat)+↑i)+↑u=port n+↑i by omega]
    exact q i li
  intro d
  constructor
  · intro q
    have r := q 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,out] at r
    have d0 : (flag d).testBit 0=(!d) := by cases d <;> decide
    rw [d0] at r
    exact (Bool.not_inj r).symm
  intro p;rwa [p]

theorem absent (a : ∀i,f i=false) (w : Bits) (n t : Nat) (d : Bool) :
    ¬Mark (run (row f w) t) (port n) d := by
  have e := board f w
  have y := (tape f w).wait (t:=t) (fun i _ => Latch.dark e (sleep e a i)) rfl
  intro q
  apply dark (i:=port n-↑t) y (by unfold port;omega) d
  intro i l
  rw [frame,show port n-↑t+↑i+↑t=port n+↑i by omega]
  exact q i l

theorem least (q : f k=true) : ∃i,First f i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : ∃i,i<k ∧ f i=true
    · obtain ⟨i,l,u⟩ := v
      exact ih i l u
    exact ⟨k,q,fun i l => Bool.eq_false_iff.mpr (fun u => v ⟨i,l,u⟩)⟩

/-- Existence of either answer is a genuinely all-time query alarm. -/
theorem alarm (f w : Bits) :
    (∃t d,Mark (run (row f w) t) (-198) d) ↔ ∃k,f k=true := by
  constructor
  · rintro ⟨t,d,h⟩
    exact Classical.byContradiction fun e => absent
      (fun k => Bool.eq_false_iff.mpr (fun u => e ⟨k,u⟩)) w 0 t d h
  rintro ⟨k,h⟩
  obtain ⟨i,a⟩ := least h
  exact ⟨_,_,((station a w 0).2.1 _).mpr rfl⟩

/-- The answer itself is guaranteed at the first hit. Later marks
at that station are unrestricted. -/
theorem first (f w : Bits) (t : Nat) (d : Bool) :
    ((∀r,r<t → ∀b,¬Mark (run (row f w) r) (-198) b) ∧ Mark (run (row f w) t) (-198) d) ↔
      ∃k,First f k ∧ t=4059+2388*k ∧ d=w k := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨k,a⟩ := (alarm f w).mp ⟨_,_,h⟩
    obtain ⟨i,b⟩ := least a
    obtain ⟨c,e,_⟩ := station b w 0
    have z : t=date i 0 := by
      by_cases l : t<date i 0
      · exact False.elim (c _ l _ h)
      by_cases m : date i 0<t
      · exact False.elim (u _ m _ ((e _).mpr rfl))
      omega
    rw [z] at h
    exact ⟨i,b,by unfold date tick time at z;omega,(e _).mp h⟩
  rintro ⟨k,h,rfl,rfl⟩
  rw [show 4059+2388*k=date k 0 by unfold date tick time;omega]
  exact ⟨(station h w 0).1,((station h w 0).2.1 _).mpr rfl⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch.Signal
