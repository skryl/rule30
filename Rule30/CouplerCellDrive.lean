import Rule30.CouplerCellResult

/-! Two fixed columns control every complete 22-tick reload.
No assumptions on any site beyond the input are required. -/
namespace Rule30.Coupler.Wicket.Cell.Drive
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 1200000

variable {x : Row} {a i : Int} {k t : Nat}

def west (t : Nat) := (0x231401:Nat).testBit (t%22)
def east (t : Nat) := (0x3dc7fe:Nat).testBit (t%22)

def body (t : Nat) :=
  [0x1aa,0x2aa,0x2ab,0x2a8,0x2ad,0x2a4,0x2bf,0x281,0x2c2,0x266,0x3ba,
   0x08a,0x1da,0x04b,0x2f8,0x20d,0x314,0x1b7,0x291,0x2fa,0x20a,0x31a].getD (t%22) 0

def path (t : Nat) : Nat → Nat
  | 0 => block 10 (body t)
  | k+1 => block 10 (body t) &&& (admissible 18 (2+39*↑t) &&&
    Center.Masks.pre 18 (bit (2+39*↑t-1)) (path (t+1) k))

set_option maxHeartbeats 12000000 in
theorem check : (block 11 0x1aa &&& path 0 22)=block 11 0x1aa := by decide +kernel

theorem follow (h : Band x a (2+39*↑t) 18 (path t k)) {j : Nat} (l : j≤k) :
    word (run x j) a 10=body (t+j) := by
  induction k generalizing x t j with
  | zero =>
    rw [show j=0 by omega,Nat.add_zero,run]
    exact (blockAt (by decide)).mp h.2
  | succ k ih =>
    obtain ⟨b,m⟩ := h
    rw [path,Nat.testBit_and,Bool.and_eq_true] at m
    cases j with
    | zero => exact (blockAt (by decide)).mp m.1
    | succ j =>
      have u : Band x a (2+39*↑t) 18 _ := ⟨b,m.2⟩
      have g := u.next (d:=false) (T:=path (t+1) k) (fixed (by decide) (Nat.and_self _))
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show 2+39*↑t+39=(2:Int)+39*↑(t+1:Nat) by omega] at g
      rw [show j+1=1+j by omega,run_add,←Nat.add_assoc]
      exact ih g (by omega)

theorem strip (h : Loaded x a) (z : x (a+10)=false) (l : t≤22) :
    word (run x t) a 10=body t := by
  have e := congrArg (fun n => n.testBit (word x a 18)) check
  dsimp only at e
  rw [Nat.testBit_and,(blockAt (by decide)).mpr (lowKey h z),Bool.true_and] at e
  have v := follow (x:=x) (a:=a) (t:=0) (k:=22) ⟨h.1,e⟩ l
  rwa [Nat.zero_add] at v

theorem shape (h : Loaded x a) (s : Sleep x a k) (l : t≤22*k) :
    word (run x t) a 10=body t := by
  by_cases b : t=22*k
  · rw [b,(iterate h s).2,body,Nat.mul_mod_right]
    rfl
  have p := strip (iterate h (k:=t/22) (fun j e => s j (by omega)))
    (s _ (by omega)) (t:=t%22) (by omega)
  rw [←run_add,show 22*(t/22)+t%22=t by omega,body,Nat.mod_mod] at p
  exact p

theorem pair (h : Loaded x a) (s : Sleep x a k) (l : t≤22*k) :
    run x t (a+8)=west t ∧ run x t (a+9)=east t := by
  have g : ∀j : Fin 22,(body j.val).testBit 8=west j.val ∧
    (body j.val).testBit 9=east j.val := by decide +kernel
  have q := g ⟨t%22,by omega⟩
  have f := shape h s l
  rw [body] at f
  simp only [body,west,east,Nat.mod_mod,←f,word_bit _ _ (show 8<10 by decide),
    word_bit _ _ (show 9<10 by decide)] at q
  exact q

end Rule30.Coupler.Wicket.Cell.Drive
