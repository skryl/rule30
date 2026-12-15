import Rule30.QuickStopAperturePath
import Rule30.QuickStopApertureData0

/-! The physical entrance and each quiet phase follow the checked
eleven-site graph. Quiet is a condition on trials, not on queue contents. -/
namespace Rule30.Quick.Stop.Free.Port.Aperture

def Quiet (x : Row) (n : Nat) := ∀ j,11*j≤n → trial x j=false

abbrev Enter (i : Nat) :=
  test i=false → start i<graph11.size ∧ graph11.phase (start i)=0 ∧
    graph11.word (start i)=14+64*i

abbrev Edge (i : Nat) (u : Bool) :=
  let a := graph11.phase i
  let b := (a+1)%11
  let z := graph11.word i
  let j := graph11.road i u
  let y := Watched.tick ((0x7c3:Nat).testBit a) (entry 11 z u) % 2048
  (b=0 → test (y/64%32)=false) →
    j<graph11.size ∧ graph11.phase j=b ∧ graph11.word j=y

private theorem enter : ∀ i : Fin 32,Enter i.val := by decide +kernel

private theorem edge : ∀ i : Fin graph11.size,∀ u : Bool,Edge i.val u := by decide +kernel

variable {x : Row} {r t i : Nat}

theorem Quiet.clock (a : Armed x) (q : Quiet x r) (l : t≤r) :
    run x t 0=(0x7c3:Nat).testBit (t%11) := by
  have d := Map.Ten.clock (a.visit (k:=t/11) (fun j f => q j (by omega)))
    (q _ (by omega)) (t:=t%11) (by omega)
  rwa [←run_add,show 11*(t/11)+t%11=t by omega] at d

theorem beginAt (a : Armed x) (q : Quiet x r) : At graph11 x 0 (start (word x)) := by
  obtain ⟨z,h,l⟩ := Upper.witness x 11
  have b : z%64=14 := (h.equal (d:=6) (by decide) (by decide)).symm.trans a.2
  have g := Map.Ten.gate h (by decide)
  obtain ⟨u,v,m⟩ := enter ⟨word x,by rw [g];omega⟩ (q 0 (by omega))
  dsimp only at u v m
  rw [show 14+64*word x=z by rw [g];omega] at m
  refine ⟨u,v,?_,?_⟩
  · rw [m];exact l
  rw [m];exact h

theorem At.ordinary (a : Armed x) (q : Quiet x r)
    (s : At graph11 x t i) (l : t+1≤r) :
    At graph11 x (t+1) (graph11.road i (outside graph11 x t)) := by
  have p := s.extend.step
  rw [q.clock a (by omega)] at p
  let y := Watched.tick ((0x7c3:Nat).testBit (t%11))
    (entry 11 (graph11.word i) (outside graph11 x t)) % 2048
  have m : Upper (run x (t+1)) 11 y := Map.trim p (by decide) rfl
  have e := edge ⟨i,s.lt⟩ (outside graph11 x t)
  dsimp only [Edge] at e
  rw [s.phase,show (t%11+1)%11=(t+1)%11 by omega] at e
  have f (z : (t+1)%11=0) : test (y/64%32)=false := by
    have d := q ((t+1)/11) (by omega)
    rwa [trial,show 11*((t+1)/11)=t+1 by omega,hit,Map.Ten.gate m (by decide)] at d
  obtain ⟨h,u,b⟩ := e f
  refine ⟨h,u,?_,?_⟩
  · rw [b];exact Nat.mod_lt _ (by decide)
  rw [b];exact m

def walk (x : Row) : Nat → Nat
  | 0 => start (word x)
  | t+1 => graph11.road (walk x t) (outside graph11 x t)

theorem path (a : Armed x) (q : Quiet x r) : Path graph11 x 0 r := by
  refine ⟨walk x,?_⟩
  intro t _ l
  refine ⟨?_,fun _ => rfl⟩
  induction t with
  | zero => exact beginAt a q
  | succ t ih => exact At.ordinary a q (ih (by omega) (by omega)) (by omega)

end Rule30.Quick.Stop.Free.Port.Aperture
