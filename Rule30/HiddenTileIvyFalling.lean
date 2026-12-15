import Rule30.HiddenTileIvySparse
import Rule30.HiddenTileIvyFirst

/-! Check a sliding detector at every tick. On every representable
cyclic tag orbit it fires exactly across the nonempty/empty boundary.
The complete schedule, including startup and any later replays of
the empty tape, follows from the first empty source step. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open Twig (state input)
open CTS (Program)
variable {x : Row} {p : Program} {w : Word} {q t : Nat}

theorem Loaded.sparse (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    falling (run x) p.size t ↔
    ∃k,t=period*k+24616 ∧ line p w k≠[] ∧ line p w (k+p.size)=[] := by
  rw [Ready.falling g (cyclic p)]
  apply exists_congr
  intro k
  rw [stateAt a,stateAt a,(a _).empty,ne_eq,(a _).empty]

theorem Loaded.window (g : Loaded x p w) (a : Fits p w) (e : Ended p w q) (t : Nat) :
    falling (run x) p.size t ↔
    ∃k,t=period*k+24616 ∧ q-p.size≤k ∧ k<q := by
  rw [g.sparse a]
  apply exists_congr
  intro k
  rw [e _,ne_eq,e _]
  omega

theorem Loaded.finish (g : Loaded x p w) (a : Fits p w) :
    (∃t,falling (run x) p.size t) ↔ w≠[] ∧ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,n,e⟩ := (g.sparse a t).mp h
    exact ⟨fun l => n (line.done (k:=0) l (Nat.zero_le _)),_,e⟩
  rintro ⟨n,h⟩
  obtain ⟨q,e⟩ := ended h
  have l := e.positive n
  have := p.positive
  exact ⟨_,(g.window a e _).mpr ⟨q-1,rfl,by omega,by omega⟩⟩

theorem Loaded.exactTrip (g : Loaded x p w) (a : Fits p w) (e : Ended p w q) (t : Nat) :
    trip (run x) p.size t ↔ 0<q ∧ t=period*(q-1)+24616 := by
  apply Pulses.single (Ready.waveAt g) (Ready.compareClock g (cyclic p)) p.positive
  intro k
  rw [stateAt a,(a _).empty,e k]

def oneTrip (r : Nat → Row) (d : Nat) := ∃t,trip r d t ∧ ∀u,trip r d u → u=t

theorem Loaded.once (g : Loaded x p w) (a : Fits p w) :
    oneTrip (run x) p.size ↔ w≠[] ∧ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h,_⟩
    exact (g.finish a).mp ⟨t,h.1⟩
  rintro ⟨n,h⟩
  obtain ⟨q,e⟩ := ended h
  exact ⟨_,(g.exactTrip a e _).mpr ⟨e.positive n,rfl⟩,fun _ z => ((g.exactTrip a e _).mp z).2⟩

theorem sparseProgram (p : Program) :
    ∃e : Encoding, (∀w,Loaded (e.row w) p w) ∧
      ∀w,Fits p w → w≠[] →
        ((∃t,falling (run (e.row w)) p.size t) ↔ Halts CTS.next CTS.halted (CTS.initial p w)) ∧
        (oneTrip (run (e.row w)) p.size ↔ Halts CTS.next CTS.halted (CTS.initial p w)) := by
  obtain ⟨e,g,_⟩ := installation p
  refine ⟨e,g,fun w a n => ?_⟩
  rw [(g w).finish a,(g w).once a,and_iff_right n]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.HiddenTile.Ivy.Fifo
