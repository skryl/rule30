import Rule30.LampStopMeterLiveChange
import Rule30.HiddenTileRestartInverse

/-!
A stationary exception test on an unbounded register. Keep the physical
program unchanged to the east of −T. Only the known, periodic clock
enters the western preparation. At the nominal date T the eastmost cell
of the terminal alternating region either locks high forever or finishes
the local eight-tick word. No external timing comparison is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000

namespace Field.Machine.Finite.Beacon.Cap
open HiddenTile (Strip)
open HiddenTile.Restart (Bar Past under realized)
open Ruler (frame)
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

def stripe : Row := fun i => decide (i%2=0)
def drive (T t : Nat) :=
  let j : Int := ↑t-↑T
  (picture (-j%20).toNat t).toNat+2*(picture (-(j+1)%20).toNat t).toNat

def close (T : Nat) (x : Row) : Row := fun j =>
  if j < -↑T then under (drive T) 0 T stripe j else x j

def rings (x : Row) := ∃t, Signal x t true

variable {x : Row} {N i T t : Nat} {j : Int}

theorem outside (x : Row) (T : Nat) : Past (close T x) (-4*↑T) := by
  have p : Past stripe 0 := fun _ _ => rfl
  intro i l
  rw [close,if_pos (by omega)]
  exact p.underneath (j:=0) (by omega) (drive T) T i (by omega)

theorem untouched (h : ↑t-↑T≤j) : run (close T x) t j=run x t j := by
  apply light_cone
  intro r l _
  exact if_neg (by omega)

def West (x : Row) := ∀j : Int,j≤0 → x j=wallpaper j

theorem western (w : West x) (h : Waits x T) (l : t<T) (a : j≤0) :
    run x t j=run wallpaper t j := by
  induction t generalizing j with
  | zero => exact w j a
  | succ t ih =>
    by_cases d : j=0
    · rw [d,h _ l,passive]; rfl
    rw [run,run,Rule30.step,Rule30.step,ih (by omega) (by omega),
      ih (by omega) (by omega),ih (by omega) (by omega)]

theorem pair (w : West x) (h : Waits x T) (l : t<T) :
    Strip (frame (close T x) t) (-↑T) 2 (drive T t) := by
  intro k e
  rw [Ruler.frame,untouched (by omega),western w h l (by omega),passive,drive]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [show -↑T+↑(0:Nat)+(↑t:Int)=↑t-↑T by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑T+↑(1:Nat)+(↑t:Int)=↑t-↑T+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem held (w : West x) (h : Waits x T) (a : run x T 0=true) (l : T≤t) :
    run (close T x) t 0=true := by
  have p : Past (run (close T x) T) 1 := by
    intro i z
    by_cases f : i=0
    · rw [f,untouched (by omega),a];rfl
    have d := realized (t:=0) (j:=0) (d:=T) (x:=close T x) (c:=drive T) (y:=stripe)
      (fun _ l => if_pos (by omega)) (fun k l => by
        rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
        exact pair w h l) i (by omega)
    rw [Nat.zero_add] at d
    exact d
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (run (close T x) T) 0 (-↑u) 0 := fun j _ a => p j (by omega)
  rw [run_add]
  simpa only [Nat.zero_add] using b.move (by decide) u 0 (by omega) (by omega)

theorem test (w : West x) (h : Waits x T) (p : T%30=22) :
    rings (close T x) ↔ run x T 0=false := by
  constructor
  · rintro ⟨t,g⟩
    have a : Waits (close T x) T := by
      intro r l
      rw [untouched (by omega)]
      exact h _ l
    have b : T≤t+7 := by
      by_cases l : T≤t+7
      · exact l
      exact (before a _ (by omega) _ g).elim
    cases r : run x T 0
    · rfl
    have e := g ⟨7,by decide⟩
    change run (close T x) (t+7) 0=false at e
    rw [held w h r b] at e
    contradiction
  intro f
  have a : First (close T x) (T-7) true := by
    apply alarm p
    intro u l
    rw [untouched (by omega)]
    by_cases s : u=T
    · rw [s,f,beat,show (T+24*0)%30=22 by omega]
      simp
      decide
    rw [h _ (by omega),decide_eq_false s,Bool.xor_false]
  exact ⟨_,a.1⟩

theorem trace (w : ∀j : Int,j≤20 → x j=wallpaper j) (h : Tap.Entry x 20 i true)
    (l : t≤due 5 i true) : run x t 0=(beat 0 t ^^ decide (t=due 5 i true)) := by
  obtain ⟨n,m,a,z⟩ := h t
  have d : drop (line x (n+20)) n=Ripple.tail := by
    funext r
    rw [drop,line,w _ (by omega),wallpaper,
        show (-((↑(n+20:Nat):Int)-↑(n+r:Nat))%20).toNat=r%20 by omega]
    have g : ∀k : Fin 20,picture k 0=(Ripple.code true false).testBit k := by decide +kernel
    exact g ⟨r%20,by omega⟩
  have f := reached a ⟨z.pulses,truncate z.mark (short true),d⟩ 5 t (by decide) l
  rw [physical _ _ _ _ (by omega),
      show (↑(n+20:Nat):Int)+↑t-↑(n+4*5+t:Nat)=0 by omega] at f
  rw [f,answer,beat,beat,show (t+24*5)%30=(t+24*0)%30 by omega]

theorem zero (w : ∀j : Int,j≤20 → x j=wallpaper j)
    (h : Tap.Entry x 20 i true) (l : N≤i) :
    rings (close (due 5 N true) x) ↔ i=N := by
  have q : due 5 N true≤due 5 i true := by unfold due;omega
  have a : Waits x (due 5 N true) := by
    intro t d
    rw [trace w h (by omega),decide_eq_false (by omega : t≠due 5 i true),Bool.xor_false]
  have p : due 5 N true%30=22 := by simp [due];omega
  rw [test (fun j r => w _ (by omega)) a p,trace w h q,beat,
    show (due 5 N true+24*0)%30=22 by omega,show (pattern 0).testBit 22=true by decide]
  simp [due]
  omega

end Field.Machine.Finite.Beacon.Cap
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
