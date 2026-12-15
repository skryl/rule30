import Rule30.CompassBellApertureSevenSoundPortPilotProgram
import Rule30.WatchHeadCanalPrime

/-!
The first possible full return packet is the one issued by the
delimiter. Every compatible packet through the first alarm travels
on that single path. In particular the installation cannot put
an indistinguishable packet in flight before the command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Compass.Pulse (Word)
open Watched.Control.Seven.Edge

variable {x : Row} {t n u m : Nat} {b : Int}

theorem incompatible (p : Pulse x (b+41)) (g : Plate (run x 74) b) : False := by
  have h := Prime.sample (m:=5) (w:=24) p (i:=74) (by decide) (by decide +kernel)
  rw [Int.add_sub_cancel] at h
  have e := (h 4 (by decide)).trans (g.2 4 (by decide)).symm
  revert e
  decide +kernel

theorem order (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n))
    (l : u≤arrival t n) (g : Return.Ready (run x u) m) : m≤Latch.distance t (13*n) := by
  have r := timing p h z l g
  have q : Sound.Quiet x u := fun i a => (first p h z).2 i (by omega)
  have start := Return.launch (q.lower (armed p)) g
  let N := Latch.distance t (13*n)
  change u+129*m=t+(55+129*N) at r
  by_cases e : m≤N
  · exact e
  let k := m-N-1
  have a := (start.arrival k).2
  rw [show 41*↑m-41*↑k=station t n+41 by
    change (41:Int)*↑m-41*↑k=41*↑N+41;unfold k;omega] at a
  exfalso
  apply incompatible a
  rw [←run_add,←run_add,show u+(129*k+74)=t by unfold k;omega]
  exact p

theorem route (p : Plate (run x t) (station t n))
    (h : run x t (station t n+31)=true) (z : Clear (run x t) (station t n))
    (l : u≤arrival t n) :
    Return.Ready (run x u) m ↔
      ∃k,m+k=Latch.distance t (13*n) ∧ u=t+55+129*k := by
  constructor
  · intro g
    have e := order p h z l g
    have v := timing p h z l g
    unfold arrival at v
    exact ⟨Latch.distance t (13*n)-m,by omega,by omega⟩
  rintro ⟨k,r,rfl⟩
  have a := (launch p h z k).2
  rw [←run_add,←Nat.add_assoc,
    show station t n-41*↑k=41*↑m by unfold station Latch.origin site;omega] at a
  exact ⟨fun i _ => a.1 i,a.2⟩

variable (p : CTS.Program) (d s : Nat) (w : Word)

theorem exactRoute (l : u≤arrival (date p d s w) s) :
    Return.Ready (run (board p d s w) u) m ↔
      CTS.halted (endAt p d w) ∧
        ∃k,m+k=Latch.distance (date p d s w) (13*s) ∧ u=date p d s w+55+129*k := by
  by_cases e : CTS.halted (endAt p d w)
  · rw [and_iff_right e,installed]
    have a := boundary p d w
    rw [show (endAt p d w).tape=[] from e] at a
    let r := slot p d s w
    have b : Queue.launch 0 w+r.u=Queue.launch r.j [] := a
    exact route (r.ready w) (r.tip b) (r.cleared b) l
  exact iff_of_false (fun g => (no p d s w e).2 ⟨u,m,g⟩) (fun g => e g.1)

theorem early (l : u<date p d s w+55) :
    ¬Return.Ready (run (board p d s w) u) m := by
  rw [exactRoute p d s w (by unfold arrival;omega)]
  rintro ⟨_,k,_,e⟩
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
