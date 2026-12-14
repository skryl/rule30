import Rule30.CompassQueueReport

/-!
A finite patch on two fixed zero tails. It installs the input rank
and the program header. The theorem below ends at Report, whose
restrictions differ from an absolute-site detector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open CTS (Program initial next halted)
open Ruler (frame)

def stamp (p : Program) (w : Word) := (panel p).P*launch 0 w+1
def start (p : Program) (w : Word) : Int := -2*(stamp p w:Int)
def stop (p : Program) : Int := (data p).length+1
def patch (p : Program) (w : Word) :=
  List.ofFn fun i : Fin (stop p+1-start p w).toNat => install p 0 w (start p w+↑i.val)

def code (p : Program) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := start p
  data := patch p

theorem prepared (p : Program) (w : Word) :
    install p 0 w=frame (panel p).e.seed (stamp p w) := (panel p).fromSeed _

theorem outside (p : Program) (w : Word) (i : Int) (h : i<start p w ∨ stop p<i) :
    install p 0 w i=false := by
  rw [prepared]
  rcases h with a|a
  · rw [frame]
    apply ((panel p).e.start.after _).2
    change _<(0:Int)-_
    unfold start at a
    omega
  have e : ∀ j>stop p, (panel p).e.seed j=false := HeadSplit.above _ _
  exact (Pulse.dark e _).2 _ a

theorem encoded (p : Program) (w : Word) :
    (code p).row w=install p 0 w := by
  funext i
  rw [Encoding.row]
  change (if i<start p w then Watched.code.right.read (start p w-i-1).toNat else
    let k := (i-start p w).toNat
    if h : k<(patch p w).length then (patch p w).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch p w).length))=install p 0 w i
  split
  · rename_i h
    rw [outside _ _ _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show start p w+↑(i-start p w).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [outside _ _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem ready (p : Program) (w : Word) : State (initial p w) ((code p).row w) := by
  refine ⟨0,?_,encoded p w⟩
  apply Fin.ext
  simp [initial,phase]

theorem observer (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      ∃ m t, Report p.size (data p).length ((code p).row w) m t :=
  correct (ready p w)

end Rule30.Rotor.Front.Pair.Compass.Queue
