import Rule30.PentaTollEastStrikeGridFifoSerialPeriod
import Rule30.DoubleRelayBobbinTrackQuadrants

/-! On the actual Fixed source, any unchanged local binary code
must translate at the full rightward speed while the terminal run
is long enough. This includes the first conditional push, since it
retains every old symbol. The theorem does not assume a plate, a
specific west controller or any particular encoded bit values. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
open DoubleRelay.Bobbin
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 740

theorem allLow (w : Word) (e : true∉w) : w=Track.Z w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,Track.Z,List.replicate_succ]
    have a : b=false := by cases b <;> simp_all
    rw [a]
    exact congrArg (List.cons false) (ih (by intro h;exact e (.tail _ h)))

theorem lastHigh (w : Word) (e : true∈w) : ∃u n,w=u++true::Track.Z n := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    by_cases a : true∈w
    · obtain ⟨u,n,h⟩ := ih a
      exact ⟨b::u,n,by rw [h];rfl⟩
    have l : b=true := (List.mem_cons.mp e).resolve_right a |>.symm
    exact ⟨[],w.length,by rw [l];exact congrArg (List.cons true) (allLow w a)⟩

def source {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :=
  Track.Binary.word Universal.program (Track.Fixed.start (Universal.number p s))

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem input : Track.Fixed.input p s=Weave.input (source p s) := rfl

theorem ending (w : Word) (m : Nat) (z : Track.Z (m+1) <:+ w) (g : Track.Both w) :
    ∃u n,m≤n ∧ w=u++true::Track.Z (n+1) := by
  obtain ⟨k,_,l⟩ := g true 0 (by decide)
  obtain ⟨v,e⟩ := z
  have h := List.mem_of_getElem? l
  rw [←e,List.mem_append,Track.Z] at h
  obtain ⟨u,n,r⟩ := lastHigh v (h.resolve_right (by simp))
  refine ⟨u,n+m,by omega,?_⟩
  rw [←e,r,List.append_assoc,List.cons_append,←Track.Z_add,Nat.add_assoc]

theorem terminal : ∃u n,37748733≤n ∧ source p s=u++true::Track.Z (n+1) := by
  have z : Track.Z 37748734 <:+ source p s :=
    Front.tail _ _ _ _ (by rw [Front.base];decide)
  have g : Track.Both (source p s) := by
    unfold source Track.Binary.word Track.Alphabet.input
    exact Track.Alphabet.raw_both _ _ (by simp)
  exact ending _ 37748733 z g

theorem many (tag : Bool → Word) (n : Nat) :
    (Track.Z n).flatMap tag=copies (tag false) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Track.Z,List.replicate_succ,List.flatMap_cons,copies]
    exact congrArg (List.append _) ih

theorem trail {x : Row} {a : Int} {w u : Word} {n : Nat}
    (tag : Bool → Word) (e : w=u++true::Track.Z (n+1))
    (h : Window.Slice x a (w.flatMap tag)) :
    Window.Slice x (a+(u.flatMap tag).length) (tag true++copies (tag false) (n+1)) := by
  rw [e,List.flatMap_append,List.flatMap_cons,many] at h
  apply Front.middle (u:=[])
  rw [List.append_nil]
  exact h

theorem fullSpeed {x : Row} {a b : Int} {t : Nat} (tag : Bool → Word)
    (width : (tag true).length=(tag false).length) (d : tag true≠tag false)
    (old : Window.Slice x a ((source p s).flatMap tag))
    (new : Window.Slice (run x t) b ((source p s).flatMap tag))
    (bound : 2*t≤37748733*(tag true).length) (lo : a-t≤b) (hi : b≤a+t) :
    b=a+t := by
  obtain ⟨u,n,l,h⟩ := terminal p s
  have v := Nat.le_trans bound (Nat.mul_le_mul_right _ l)
  have r := displacement width d (trail tag h old) (trail tag h new) v (by omega) (by omega)
  omega

theorem wall {x : Row} {a b : Int} (tag : Bool → Word)
    (width : (tag true).length=(tag false).length) (d : tag true≠tag false)
    (old : Window.Slice x a ((source p s).flatMap tag))
    (lo : a-1572864≤b) (hi : b<a+1572864) :
    ¬Window.Slice (run x 1572864) b ((source p s).flatMap tag) := by
  intro new
  obtain ⟨i,k,_,_⟩ := lastDiff width d
  have r := fullSpeed p s tag width d old new (by omega) (by omega) (by omega)
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
