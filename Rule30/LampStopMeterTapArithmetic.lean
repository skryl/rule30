import Rule30.LampStopMeterTapCompare

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 15000000

/-!
Every traversed arithmetic switch admits a physical intervention. The
replacement carry enters the next digit, including its contribution to
the unbounded pulse count, then runs the entire remaining script.
-/

namespace Field.Machine.Finite.Beacon.Tap.Arithmetic
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {p : Station.Program} {q : Bits} {k m n d : Nat}

def routes (p : Station.Program) : Nat → List Bool
  | 0 => []
  | k+1 => Select.finish ++ ((p k).word ++ routes p k)

theorem length (p : Station.Program) (k : Nat) : width (routes p k)=856*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [routes,count,count,show width Select.finish=56 by rfl,
      Station.Digit.word,(shape _ _ _).2,ih]
    omega

theorem placed (a : ∀j<k,q j=false) (h : n+Station.edge k=d) :
    drop (line (Station.board p q) d) n=prefixTape (routes p k) Ripple.tail := by
  induction k generalizing n with
  | zero => exact Station.tail h
  | succ k ih =>
    have f : n+Station.edge k+856=d := by unfold Station.edge at *;omega
    rw [routes,pack,pack,Station.standby f (a k (by omega)),
      Station.strip (k:=k) (by omega),ih (fun j l => a j (by omega)) (by omega)]

theorem installed (p : Station.Program) (a : ∀j<k,q j=false) :
    Installed (Station.board p q) (Station.edge k) (routes p k) :=
  ⟨by rw [length];rfl,fun _ => placed a rfl⟩

theorem passed (p : Station.Program) (k : Nat) (r : Registers) :
    ∃j, (Station.traverse p k r).pulses=r.pulses+j ∧
      Works (register r.data) (register (Station.traverse p k r).data) (routes p k) j := by
  induction k generalizing r with
  | zero => exact ⟨0,rfl,identity r.data⟩
  | succ k ih =>
    obtain ⟨j,g,h⟩ := ih ((p k).process ⟨r.data,r.pulses+3⟩)
    rw [Station.traverse,routes]
    refine ⟨3+((p k).toll r.data+j),?_,?_⟩
    · rw [g]
      simp only [Station.Digit.process]
      omega
    · exact Works.follow (Finite.idle r.data)
        (Works.follow (Field.execute r.data (p k).a (p k).b (p k).op) h)

def partialResult (p : Station.Program) (k : Nat) : Nat → Registers
  | 0 => (p (k+1)).process ⟨true,0⟩
  | r+1 =>
    let a := partialResult p (k+1) r
    (p (k+1)).process ⟨a.data,a.pulses+3⟩

theorem receives (p : Station.Program) (h : Asked q m) (r : Nat) (a : m=k+1+r) :
    let y := partialResult p k r
    Entry (Station.board p q) (Station.edge (k+1)) y.pulses y.data := by
  dsimp only
  induction r generalizing k with
  | zero =>
    rw [Nat.add_zero] at a
    intro limit
    have e : limit+2+Station.edge (k+1)+856=limit+2+856+Station.edge (k+1) := by omega
    have g := Station.start (p:=p) e (show q (k+1)=true by rw [←a]; exact h.1)
    have t := Station.process (r:=⟨true,0⟩) (k:=k+1) (by omega) (by omega) g
    rw [show limit+2+56+800=limit+2+856 by omega] at t
    exact ⟨limit+2+856,by omega,by omega,t⟩
  | succ r ih =>
    intro limit
    obtain ⟨n,l,b,f⟩ := ih (k:=k+1) (by omega) limit
    have w := Station.standby (n:=n) (d:=n+Station.edge (k+1+1)) (p:=p)
      (by unfold Station.edge;omega) (h.2 (k+1) (by omega))
    have z := elapsed (Finite.idle _) b f w
    rw [show width Select.finish=56 by rfl] at z
    let y := partialResult p (k+1) r
    have j := Station.process (r:=⟨y.data,y.pulses+3⟩) (k:=k+1)
      (by unfold Station.edge;omega) (by omega) z
    rw [show n+Station.edge (k+1+1)=n+856+Station.edge (k+1) by unfold Station.edge;omega,
        show n+56+800=n+856 by omega] at j
    exact ⟨n+856,by omega,by omega,j⟩

def resume (p : Station.Program) (k : Nat) (r : Registers) :=
  Station.traverse p k ((p k).process ⟨!r.data,r.pulses+3⟩)

theorem causal (p : Station.Program) (h : Asked q m) (l : k<m) :
    let y := partialResult p k (m-(k+1))
    let z := resume p k y
    Effect (Station.board p q) (Station.edge (k+1)) y.pulses y.data z.pulses z.data := by
  let y := partialResult p k (m-(k+1))
  let t := (p k).process ⟨!y.data,y.pulses+3⟩
  have a := receives (k:=k) p h (m-(k+1)) (by omega)
  have s := installed (k:=k+1) p (q:=q) (fun j z => h.2 j (by omega))
  rw [routes] at s
  obtain ⟨j,g,r⟩ := passed p k t
  have u : Works (register (!y.data)) (register (Station.traverse p k t).data)
      ((p k).word ++ routes p k) ((p k).toll (!y.data)+j) := Works.follow (Field.execute (!y.data) (p k).a (p k).b (p k).op) r
  change Effect _ _ _ _ (Station.traverse p k t).pulses _
  rw [g,show t.pulses+j=y.pulses+3+((p k).toll (!y.data)+j) by
    unfold t Station.Digit.process;dsimp only;omega]
  exact effect a s ordinary u

end Field.Machine.Finite.Beacon.Tap.Arithmetic
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
