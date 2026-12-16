import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoHear
import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoRewrite

/-! A generated length change suppresses the actual later payload before delivery. A generated payload change sets the received bit. First-pair timing survives both changes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
variable {x y : Row} {s d : Int} {n i t : Nat} {q b : Bool}

/-- Only the indicated suffix is needed. -/
def Same (x y : Row) (d : Int) := ∀z≥d,x z=y z

theorem Same.value (h : Same x y d) (l : d+↑t≤s) : run x t s=run y t s :=
  light_cone (fun j a _ => h j (by omega))

theorem Same.after (h : Same x y d) (t : Nat) : Same (run x t) (run y t) (d+t) :=
  fun _ l => h.value l

theorem Same.modify (h : Same x y d) (s : Int) (b : Bool) :
    Same (store x s b) (store y s b) d := by
  intro z l
  rw [store,store,h z l]

def Result (x : Row) (s : Int) (t : Nat) (q b : Bool) :=
  FirstLow x s t ∧ run x (t+20) s=q ∧ run x (t+22) s=(q && b)

theorem Result.copy (g : Result y s t q b) (h : Same x y d) (l : d+↑(t+22)≤s) :
    Result x s t q b := by
  constructor
  · exact g.1.copy (fun _ u => h.value (by omega))
  rw [h.value (by omega),h.value (by omega)]
  exact g.2

theorem Result.classify (h : Result x s t q b) (j : Nat) (z : Bool) :
    Reports x s j z ↔ (j=t+20 ∧ z=q) ∨ (q=true ∧ j=t+22 ∧ z=b) := by
  obtain ⟨k,a,c⟩ := h
  constructor
  · rintro ⟨u,f,e,g⟩
    rw [f.unique k,a] at g
    rcases g with rfl|⟨rfl,m⟩
    · exact Or.inl ⟨rfl,e.symm.trans a⟩
    rw [m,Bool.true_and] at c
    exact Or.inr ⟨m,rfl,e.symm.trans c⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact ⟨_,k,a,Or.inl rfl⟩
  rw [Bool.true_and] at c
  exact ⟨_,k,c,Or.inr ⟨rfl,a⟩⟩

def flight (n : Nat) := 60*n-36

theorem remaining (e : i<n) : opening i+36+flight n=arrival n i := by
  unfold arrival opening flight
  omega

theorem result (h : Ready y (anchor n i-18) q b) (e : i<n) :
    Result y (detector n i) (flight n) q b := by
  have z := h.front
  rw [show anchor n i-18=detector n i-1+3*↑(2*(5*n-3))
      by unfold detector;omega] at z
  have a := bell z (by omega)
  rw [Int.sub_add_cancel,show 6*(2*(5*n-3))=flight n by unfold flight;omega] at a
  have r := voltage (move h (5*n-3))
  rw [show anchor n i-18-6*↑(5*n-3)+1=detector n i by unfold detector;omega,
      ←run_add,←run_add,show 12*(5*n-3)=flight n by unfold flight;omega] at r
  exact ⟨a,r⟩

def lengthCut (x : Row) (n i : Nat) :=
  store (run x (opening i+24)) (anchor n i-3) false
def dataCut (x : Row) (n i : Nat) (b : Bool) :=
  store (run x (opening i+36)) (anchor n i-5) b

theorem shared (p : Data) (e : i<n) :
    Same (board p n) (localRow p n i) (edge n i) := fun _ h => same e h

theorem lengthControl (p : Data) (e : i<n) (u : (p i).1=true) :
    let z := run (lengthCut (board p n) n i) 12
    z (anchor n i-5)=false ∧ Result z (detector n i) (flight n) false (p i).2 := by
  have a := move (aligned p e) 2
  rw [u,view,←run_add,show 12*2=24 by rfl,show anchor n i-6*↑(2:Nat)=anchor n i-12 by omega] at a
  have z := shorten a
  rw [show anchor n i-12+9=anchor n i-3 by omega,
      show anchor n i-12-6=anchor n i-18 by omega] at z
  have w := (((shared p e).after (opening i+24)).modify (anchor n i-3) false).after 12
  have l := margin e
  have r := remaining e
  constructor
  · have k := (register z).2.1
    rw [show anchor n i-18+13=anchor n i-5 by omega] at k
    exact (w _ (by unfold detector at *;omega)).trans k
  exact (result z e).copy w (by omega)

theorem dataControl (p : Data) (e : i<n) (u : (p i).1=true) (b : Bool) :
    Result (dataCut (board p n) n i b) (detector n i) (flight n) true b := by
  have a := move (aligned p e) 3
  rw [u,view,←run_add,show 12*3=36 by rfl,show anchor n i-6*↑(3:Nat)=anchor n i-18 by omega] at a
  have z := payload a b
  rw [show anchor n i-18+13=anchor n i-5 by omega] at z
  have w := ((shared p e).after (opening i+36)).modify (anchor n i-5) b
  exact (result z e).copy w (by have := margin e;have := remaining e;omega)

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
