import Rule30.WatchHeadCanalDockEchoTrial

/-! The silent companion runs forever and appends 10 every other
command. Before translation its entire initial row is identical to
every bare odd-length input with a generated hit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)

def quiet (n : Nat) := prior (n+2)++[false]
def loop := source [true,false]

theorem line (j : Nat) : prior j++[false]=true::zeros (2*j+1) := by
  rw [prior,List.cons_append,zeros,zeros,show [false]=List.replicate 1 false by rfl,
    List.replicate_append_replicate]

theorem extent (n : Nat) : (quiet n).length=span n := by
  rw [quiet,List.length_append,priorSize,List.length_singleton,span]
  omega

theorem plain (s : Deck) (m l : Nat) :
    strip s m (true::zeros l)=s.base (tick m) := by
  funext x
  apply unchanged
  intro j _ p _
  simp [zeros,List.getElem?_replicate] at p

theorem fixed (s : Deck) (n : Nat) :
    board s (span n) (quiet n)=s.base (tick (span n)) := by
  funext i
  rw [board,extent,Int.add_sub_cancel,quiet,line,plain]

theorem translated (s : Deck) (n j : Nat) :
    board s (span n) (prior j)=fun i =>
      board s (span n) (quiet n) (i+↑(tick (2*j+1))-↑(tick (span n))) := by
  funext i
  rw [board,priorSize,prior,plain,fixed]

theorem start (n : Nat) :
    iterateSource CTS.next (source (quiet n)) (span n)=loop ∧
    ∀ i<span n, ¬goal.marked (iterateSource CTS.next (source (quiet n)) i) := by
  obtain ⟨a,_,p⟩ := consume (n+2) [false]
  have h : span n=2*(n+2)+1+1 := by unfold span;omega
  rw [h]
  unfold source quiet
  constructor
  · rw [Latch.Scan.add,a];rfl
  intro i l
  by_cases q : i<2*(n+2)+1
  · exact p i q
  rw [show i=2*(n+2)+1 by omega,a]
  exact fun g => Bool.false_ne_true (Option.some.inj g.2)

theorem repeatAt (j : Nat) : iterateSource CTS.next loop (2*j)=loop := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega,Latch.Scan.add]
    exact ih

theorem productive (n j : Nat) :
    let y := iterateSource CTS.next (source (quiet n)) (span n+2*j)
    y=loop ∧ y.tape.head?=some true ∧ prog.rules y.phase=[true,false] ∧
    (CTS.next y).tape=[false,true,false] ∧ CTS.next (CTS.next y)=y := by
  dsimp only
  rw [Latch.Scan.add,(start n).1,repeatAt]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem negative (n : Nat) : ¬marked (quiet n) := by
  rintro ⟨i,g⟩
  by_cases h : i<span n
  · exact (start n).2 _ h g
  let k := (i-span n)/2
  rcases (show i=span n+2*k ∨ i=span n+2*k+1 by unfold k;omega) with e|e
  · rw [e,(productive n k).1] at g
    exact (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
  rw [e,Latch.Scan.add,(productive n k).1] at g
  exact Bool.false_ne_true (Option.some.inj g.2)

theorem dark (s : Deck) (n t : Nat) :
    ¬detector.fires (run ((code s (span n)).row (quiet n)) t) := by
  rw [placed,fixed]
  exact s.quiet _ _

theorem visits {s : Deck} (g : Tag.Good s) (n t : Nat) :
    Tag.read (run ((code s (span n)).row (quiet n)) t)=
      if tick (span n)≤t ∧ t≤tick (span n)+s.gap then Tag.due (t-tick (span n)) else 0 := by
  rw [placed,fixed,Tag.reference g]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
