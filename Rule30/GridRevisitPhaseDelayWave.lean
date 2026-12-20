import Rule30.GridRevisitPhaseDelayStage
import Rule30.GridRevisitPhaseDelayIdle

/-!
At every tick before the pulse reaches the final read section,
the station sees exactly its unperturbed background. During the
final read, the active prefix certificate rules out either report
until the cell carrying the answer arrives.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Packet (Has)
open Ruler (frame)
open Tally (Section mark)

variable {v : Unary.Program} {x : Row} {j : Int} {t k r : Nat} {s : State}

theorem observed (h : Launched x j k v) (a : Bridge.Arrival x (j-9966*↑k) (18+64*k) s r)
    (w : Section.sample.On x (j-9966*↑k) (18+64*k))
    (l : t≤r) (q : r+mark s=time k) (b : Nat) (u : b<17) :
    run x t (j-175+↑b)=dark v t b := by
  let m := (t+174-b)/4983
  let c := (t+174-b)%4983
  have e : t+174=4983*m+c+b := by unfold m c;omega
  have ec : c<4983 := by unfold c;omega
  unfold time at q
  have g : m≤2*k := by omega
  change _=if c<1194 then (body true (18+32*m+t)).testBit (1193-c)
    else (Unary.body (v m) (18+32*m+t+13)).testBit (4982-c)
  split
  next z =>
    have f : Unary.Read (frame x t) (j-4983*↑m) (18+32*m+t) := by
      by_cases i : m=2*k
      · rw [show j-4983*↑m=j-9966*↑k by omega,show 18+32*m=18+64*k by omega]
        exact w.wait (fun n y => a.1 n (by omega))
      obtain ⟨o,v,h1,h2,h3⟩ := command h m
      have f : mark o≤514 := by cases o <;> decide
      exact h2.wait (t:=t) (fun n y => h1.1 n (by omega))
    have y := f (1193-c) (by omega)
    rw [frame,show j-4983*↑m-1194+↑(1193-c:Nat)+↑t=j-175+↑b by omega] at y
    exact y
  next z =>
    have y := protect h m (by omega) (4982-c) (by omega) (t:=t) (by omega)
    rw [frame,show j+limit m+↑(4982-c:Nat)+↑t=j-175+↑b by unfold limit;omega,
      show 31+32*m+t=18+32*m+t+13 by omega] at y
    exact y

theorem before (h : s.On x j) (r : Unary.Read x j s.phase) (l : t<mark s) (d : Bool) :
    ¬Mark (frame (view x (j-1194)) t) (↑(point (mark s-t):Nat)) d := by
  have f : Has (view x (j-1194)) 0 1194 (body true s.phase) := by
    intro i z
    rw [view,Int.zero_add]
    exact (r i z).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro i z
    rw [view,show j-1194+(0+↑(1194:Nat)+↑i)=j+↑i by omega]
    exact (h i z).symm
  exact absent (certificate (f.append u) (readers s)) l d

theorem earlier (h : Launched x j k v) (l : t<time k) (d : Bool) :
    ¬Mark (run x t) (j-175) d := by
  obtain ⟨s,r,a,w,f⟩ := h.stage
  have q : r+mark s=time k := f
  intro y
  by_cases e : t≤r
  · obtain ⟨b,u,z⟩ := mismatch v t d
    exact z ((observed h a w e q b u).symm.trans (y b u))
  have z : Unary.Read (frame x r) (j-9966*↑k) s.phase := (w.wait a.1).rephase a.2.2
  apply before a.2.1 z (t:=t-r) (by omega) d
  intro i b
  rw [Tap.plane,←Ruler.add,show r+(t-r)=t by omega,view,frame,
    show j-9966*↑k-1194+(↑(point (mark s-(t-r)))+↑i)+↑t=j-175+↑i by
      unfold point;unfold time at q l;omega]
  exact y i b


theorem written (h : s.On x j) (r : Unary.Read x j s.phase) :
    Mark (frame x (mark s)) (j-675) (Tap.value s) := by
  let m := j-1194
  have f : Has (view x m) 0 (span true) (body true s.phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have u : Has (view x m) (0+↑(span true)) s.width s.code := by
    intro i l
    rw [view,show m+(0+↑(span true)+↑i)=j+↑i by
      rw [show span true=1194 by rfl];unfold m;omega]
    exact (h i l).symm
  have z := Tap.left s
  rw [Tap.before,Bool.and_eq_true,Bool.and_eq_true] at z
  have y := (TagRelay.Sixteen.Ending.begin (f.append u)).advance z.1.1
  have e := (TagRelay.Sixteen.Ending.begin y.1).step z.1.2
  rw [←Ruler.add,Tap.plane] at e
  have a : ∀b : Fin 17, 519+b.val<Tap.room s ∧
    (Plan.Packed.update 1 (Tap.middle s)).testBit (519+b.val)=
      (pattern (Tap.value s)).testBit b.val := by cases s <;> decide +kernel
  intro i l
  have g := e.fixed (519+i) (a ⟨i,l⟩).1
  rw [view,show m+(0+↑(519+i:Nat))=j-675+↑i by unfold m;omega] at g
  exact g.symm.trans (a ⟨i,l⟩).2

theorem now (h : Launched x j k v) : Mark (run x (time k)) (j-175) (Unary.eval v true (2*k)) := by
  obtain ⟨s,t,a,b,d⟩ := h.stage
  have f : Unary.Read (frame x t) (j-9966*↑k) s.phase := (b.wait a.1).rephase a.2.2
  have l := (Tap.enter a.2.1 f).raw
  have u := written a.2.1 f
  rw [show Tap.start s+1=mark s by rfl,←Ruler.add,d,
    frame,show j-9966*↑k-↑(span true)+519+↑(time k)=j-175 by
      rw [show span true=1194 by rfl];unfold time;omega,h.raw] at l
  rw [←Ruler.add,d,←l] at u
  intro i z
  have g := u i z
  rw [frame,show j-9966*↑k-675+↑i+↑(time k)=j-175+↑i by unfold time;omega] at g
  exact g

theorem unique (h : Launched x j k v) (e : Bool) :
    Mark (run x (time k)) (j-175) e ↔ e=Unary.eval v true (2*k) := by
  constructor
  · intro g
    have y := g 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,h.raw,show (pattern e).testBit 0=e by
      cases e <;> decide] at y
    exact y.symm
  intro l
  rw [l]
  exact now h

theorem Launched.marked (h : Launched x 0 k v) :
    (∀i,i<time k → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x (time k)) (-175) e ↔ e=Unary.eval v true (2*k)) := by
  have u := unique h
  rw [Int.zero_sub] at u
  exact ⟨fun _ l => earlier h l,u⟩

theorem detected (h : In x 0 k) :
    (∀i,i<time k → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e,Mark (run x (time k)) (-175) e ↔ e=bit k) ∧
    Unary.Live (run x (time k)) (-694) (bit k) loop ∧
    ∀n,run x (time k+7484*n) (-175-2482*↑n)=(bit k ^^ !bit n) := by
  have g : Launched x 0 k loop := h
  have u := g.marked
  rw [alternate,show (true ^^ !bit k)=bit k by cases bit k <;> decide] at u
  exact ⟨u.1,u.2,h.enter,h.later⟩

/-- The first match at sites −175 through −159 needs no timing input.
The bit at −175 is itself a live operand for the infinite continuation. -/
theorem report (u : Data) :
    let x := row u
    let t := time (count u)
    let d := decide (dot u%2=0)
    (∀i,i<t → ∀e,¬Mark (run x i) (-175) e) ∧
    (∀e, Mark (run x t) (-175) e ↔ e=d) ∧
    Unary.Live (run x t) (-694) d loop ∧
    ∀n,run x (t+7484*n) (-175-2482*↑n)=(d ^^ !bit n) := by
  rw [←answer]
  exact detected (loaded u)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
