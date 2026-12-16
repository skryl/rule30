import Rule30.ForwardLoomBraidBell110DockAbsent

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

variable {x : Row} {d : Bool}

/-- Read site −878 for thirteen ticks at every possible start time. -/
theorem vertical (h : Raw x d) (t : Nat) : mark x t ↔ t%69936=1321 ∧ d=false :=
  h.detector absent t

theorem clock (b : Bool) (east : Row) (t : Nat) :
    mark (board b east) t ↔ ∃k,t=69936*k+1321 ∧ b=false := by
  rw [vertical (starts _ _)]
  constructor
  · rintro ⟨e,z⟩
    exact ⟨t/69936,by omega,z⟩
  rintro ⟨k,rfl,z⟩
  exact ⟨by omega,z⟩

theorem change (east : Row) (n t : Nat) :
    Matches (switched (board true east) n false) t ↔
    ∃k,n≤k ∧ t=69936*k+1321 := by
  rw [(starts true east).starts absent]
  unfold period
  constructor
  · rintro ⟨e,z⟩
    split at z
    · contradiction
    exact ⟨t/69936,by omega,by omega⟩
  rintro ⟨k,h,rfl⟩
  exact ⟨by omega,if_neg (by omega)⟩

/-- A nineteen-cell row word that forces the vertical word for every exterior. -/
def detector : Detector where
  start := -890
  pattern := List.ofFn fun i : Fin 19 => (380385:Nat).testBit i.val
  nonempty := by
    intro h
    have l := congrArg List.length h
    rw [List.length_ofFn,List.length_nil] at l
    omega

theorem fires (x : Row) : detector.fires x ↔ Has x (-890) 19 380385 := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact (h ⟨i,by rw [List.length_ofFn];exact l⟩).symm
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  exact (h i.val l).symm

set_option maxHeartbeats 4000000

theorem forces : ∀w : Fin 64,∀i : Fin 13,
    (evolve (join 1 19 380385 w.val) i.val).testBit (12-i.val)=(350:Nat).testBit i.val := by
  decide +kernel

theorem implies {t : Nat} (a : detector.fires (run x t)) : mark x t := by
  let v (i : Nat) := run x t (-890+↑(19:Nat)+i)
  have w : Has (run x t) (-890+↑(19:Nat)) 6 (Plan.Packed.pack v 6) := by
    intro j l
    simp [Plan.Packed.pack_bit,l,v]
  have q := ((fires _).mp a).append w
  intro i
  have z := q.after i.val (m:=13-i.val) (by omega) (12-i.val) (by omega)
  rw [←run_add,show (-890:Int)+↑i.val+↑(12-i.val:Nat)=sensor by unfold sensor;omega] at z
  exact z.symm.trans (forces ⟨Plan.Packed.pack v 6,Plan.Packed.pack_lt v 6⟩ i)

theorem seen : ∀i : Fin 19,(evolve (Home.packed 0) 316).testBit (344+i.val)=
    (380385:Nat).testBit i.val := by decide +kernel

theorem launchEvent (h : Raw x false) : detector.fires (run x 1321) := by
  have u : Home.Corridor (launch x) 5785 0 := h.flight.launching.free
  obtain ⟨_,z,a,b⟩ := u
  have g := a.raw.after 316 (m:=363) (by decide)
  rw [fires]
  intro i l
  have r := g (344+i) (by omega)
  rw [show (-732:Int)+↑(316:Nat)+↑(344+i:Nat)= -72+↑i by omega] at r
  have p := Ruler.same b 316 (-388+↑i) (by unfold Home.rail;omega)
  rw [Ruler.frame,Ruler.frame,show (-388:Int)+↑i+↑(316:Nat)= -72+↑i by omega,
    launched,view_run,←run_add,view,show (-818:Int)+(-72+↑i)= -890+↑i by omega] at p
  exact (seen ⟨i,l⟩).symm.trans (r.trans p.symm)

theorem spatial (h : Raw x d) (t : Nat) : detector.fires (run x t) ↔ mark x t := by
  refine ⟨implies,?_⟩
  intro a
  obtain ⟨e,rfl⟩ := (vertical h _).mp a
  have z := launchEvent (h.forever (t/period))
  rwa [←run_add,show period*(t/period)+1321=t by unfold period;omega] at z

theorem alarm (b : Bool) (east : Row) (t : Nat) :
    detector.fires (run (board b east) t) ↔ ∃k,t=69936*k+1321 ∧ b=false := by
  rw [spatial (starts _ _) t,clock]

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
