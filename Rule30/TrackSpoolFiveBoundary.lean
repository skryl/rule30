import Rule30.TrackSpoolFiveHalt

/-! Caution at width one. The three exceptional positions survive
the first short cuts and lead back to the growing pair. Doubling
the input coding changes the source outcome on this exact word. -/
namespace Rule30.TrackSpool.Five
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def exampleWord : Word := vector [0,1,0,1,0,1,1,1,1,1,1,1]

theorem reaches : machine.state (true,Depth.word 0 0 exampleWord) 7=(true,pair) := by
  decide +kernel

theorem exception :
    ¬Halts CTS.next CTS.halted (Depth.source 0 exampleWord) ∧
    (∀ d,0<d → Halts CTS.next CTS.halted (Depth.source d exampleWord)) := by
  constructor
  · change ¬Weave.Stops machine.compile (true,Depth.word 0 0 exampleWord)
    rw [Track.shifted machine _ 7,reaches]
    exact TrackSpool.alive
  intro d h
  exact (halts h (bs:=exampleWord) (by decide) (by decide)).mpr (by decide)

theorem field {d e r : Nat} {bs : Word} (a : 0<d) (ne : bs≠[]) (h : bs.count false≤4)
    (p : 0<r) (g : Second.span r*bs.length≤e) (z : Int) :
    Cross.raw (Second.load z r bs) (Second.time e)
      (Second.post (Second.tail (Second.top z r) r bs.length) r-14)=false ↔
        Halts CTS.next CTS.halted (Depth.source d bs) := by
  have u := stripe (endAt z g ne) p (show 14<20 by decide)
  rw [(marks _).2.2.2] at u
  rw [signal a ne h]
  exact iff_of_eq (congrArg (fun t => t=false) (Option.some.inj u).symm)

end Rule30.TrackSpool.Five
