import Rule30.Quad.GliderThresholdPattern

/-! The last 80 samples on the silent branch. The upper 160 bits at
the start and the lower 68 bits at the end determine the entire
local trace by left permutivity. -/
namespace Rule30.Quad.Glider.Threshold
open Ruler Packet Plan.Packed

variable {x : Row} {j : Int} {a n t : Nat}

private theorem backOne (h : Has (frame x 1) j n (update 1 a))
    (u : ∀ i : Nat,n≤i → i<n+2 → a.testBit i=x (j+↑i)) : Has x j (n+2) a := by
  suffices ∀ d i : Nat,n≤i+d → i<n+2 → a.testBit i=x (j+↑i) from
    fun i e => this n i (by omega) e
  intro d
  induction d with
  | zero => exact u
  | succ d ih =>
    intro i hi e
    by_cases g : n≤i
    · exact u _ g e
    have z := h i (by omega)
    rw [Courier.tick,update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,show 1*1+i=i+1 by omega,show 2*1+i=i+2 by omega,
      ih (i+1) (by omega) (by omega),ih (i+2) (by omega) (by omega),
      show j+↑(i+1:Nat)=j+↑i+1 by omega,show j+↑(i+2:Nat)=j+↑i+2 by omega] at z
    let b := x (j+↑i+1)
    let c := x (j+↑i+2)
    change localRule (a.testBit i) b c=localRule (x (j+↑i)) b c at z
    have w := congrArg (fun v => localRule v b c) z
    simpa only [Courier.cancel] using w

theorem reconstruct (h : Has (frame x t) j n (evolve a t))
    (u : Has x (j+↑n) (2*t) (a >>> n)) : Has x j (n+2*t) a := by
  induction t generalizing x a with
  | zero => simpa [origin,evolve] using h
  | succ t ih =>
    rw [evolve,show t+1=1+t by omega,add] at h
    have y := after u 1 (m:=2*t) (by omega)
    have eq : evolve (a >>> n) 1=update 1 a >>> n := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [evolve,update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
      congr 3 <;> omega
    rw [eq] at y
    have z := ih (a:=update 1 a) h y
    rw [show n+2*(t+1)=n+2*t+2 by omega]
    apply backOne z
    intro i hi e
    have g := u (i-n) (by omega)
    rwa [Nat.testBit_shiftRight,show n+(i-n)=i by omega,
      show j+↑n+↑(i-n:Nat)=j+↑i by omega] at g

def seamWord := 0x71472754e76cedeafd47407832af0ae08549b77a9f0966c23552ae5d5

theorem seamHigh (c : Tally.Card) (r : Nat) (e : r%46=12) :
    agree 160 (Tally.tile c r) (seamWord >>> 68)=true := by
  rw [Tally.tile_eq (u:=12) e]
  cases c with
  | probe a b => cases a <;> cases b <;> decide +kernel
  | _ => decide +kernel

theorem seamReady (u : Has (run x t) (-66) 160 (seamWord >>> 68))
    (h : ∀ k : Int,k<14 → run x (t+80) k=Latched.seed false k) :
    Has (run x t) (-134) 228 seamWord := by
  have z : Has (frame (run x t) 80) (-134) 68 (evolve seamWord 80) := by
    have cert : ∀ i : Fin 68,(evolve seamWord 80).testBit i.val=
        Latched.seed false (-54+↑i.val) := by decide +kernel
    intro i hi
    rw [frame,←run_add,show -134+↑i+↑(80:Nat)=(-54:Int)+↑i by omega,h _ (by omega)]
    exact cert ⟨i,hi⟩
  exact reconstruct z u

def dark (d : Nat) :=
  if d<80 then (evolve seamWord d).testBit (80-d) else Latched.col 54 (d-80)

theorem seamSample (u : Has (run x t) (-134) 228 seamWord)
    (h : Latched.Ready (run x (t+80)) false 0) (d : Nat) :
    run x (t+d) (-54)=dark d := by
  rw [dark]
  split
  next e =>
    have z := after u d (m:=80-d+1) (by omega) (80-d) (by omega)
    rw [frame,←run_add,show -134+↑(80-d:Nat)+↑d=(-54:Int) by omega] at z
    exact z.symm
  have z := (h.run (d-80)).1 54
  rw [←run_add,show t+80+(d-80)=t+d by omega] at z
  exact z

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem still (d : Nat) : ¬∀ i : Fin 13,dark (d+i.val)=(2292:Nat).testBit i.val := by
  have cert : ∀ r : Fin 97, ¬∀ i : Fin 13,dark (r.val+i.val)=(2292:Nat).testBit i.val := by
    decide +kernel
  by_cases g : d<97
  · exact cert ⟨d,g⟩
  intro h
  apply cert ⟨80+(d-80)%17,by omega⟩
  intro i
  dsimp only
  rw [←h,dark,dark,if_neg (by omega),if_neg (by omega),Latched.col,Latched.col,
    Latched.read,Latched.read]
  congr 1
  omega

theorem silent (u : Has (run x t) (-66) 160 (seamWord >>> 68))
    (h : ∀ k : Int,k<14 → run x (t+80) k=Latched.seed false k) (s : Nat) (e : t≤s) :
    ¬signal x s := by
  have r : Latched.Ready (run x (t+80)) false 0 := by
    apply Latched.start
    · intro i
      rw [h _ (by omega),Latched.seed,if_pos (by omega),show (- -(i:Int)).toNat=i by omega]
    intro i hi g
    rw [h _ (by omega),Latched.seed,if_neg (by omega)]
  intro f
  apply still (s-t)
  intro i
  rw [←seamSample (seamReady u h) r,show t+(s-t+i.val)=s+i.val by omega]
  exact f i

end Rule30.Quad.Glider.Threshold
