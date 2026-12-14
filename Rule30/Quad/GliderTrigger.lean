import Rule30.Quad.GliderRead

/-!
Two independent input fields launch a marker exactly on a joint 1.
Behind the trigger there can be arbitrarily many independent hidden
records, none affected by the activation.
-/
namespace Rule30.Quad.Glider
open Packet Plan.Packed Ruler

def firstMask : Nat :=
  0xdae3c0d614e107497a733773d67de3f39bedc13931e5f599dd3863b3b1219780000

def lastMask : Nat :=
  0x3f61990a5ae25a48702d5ba72e1a9b190930bdd95c1314f00a061766a645c0000000000000000000000000000000000000000000000000000000000000000000

def gate (a b : Bool) : Nat :=
  0x2f75088efea3e3773358ebed5d74ccc9a747c60abb32f800d743a61961e32aae9e4ae4b95eddd0e754e10d670357bd37a60a2e10766dfaa3aa1c3574d02a1fd
  ^^^ (if a then firstMask else 0) ^^^ (if b then lastMask else 0)

theorem disjoint :
    (firstMask &&& lastMask)=0 ∧ firstMask<2^268 ∧ (lastMask &&& ones 270)=0 := by
  decide +kernel

theorem inputs (a b : Bool) : (gate a b).testBit 19=a ∧ (gate a b).testBit 270=b := by
  decide +revert +kernel

structure Start (x m : Row) (a b : Bool) : Prop where
  gate : Has x 0 510 (Glider.gate a b)
  bank : ∀ j≥510,x j=Hidden.bank m (j-510)

variable {x m : Row} {a b : Bool}

private theorem shift (v : Row) (t : Nat) (j : Int) :
    run (fun i => v (i-510)) t j=run v t (j-510) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show j-1-510=j-510-1 by omega,
      show j+1-510=j-510+1 by omega]

theorem Start.higher (h : Start x m a b) (t : Nat) (j : Int) (hj : 510≤j) :
    frame x t j=frame (Hidden.bank m) t (j-510) := by
  have s := Ruler.same (y:=fun i => Hidden.bank m (i-510)) h.bank t j hj
  rw [s,frame,shift,frame,show j+↑t-510=j-510+↑t by omega]

theorem Start.retained (h : Start x m a b) (n : Nat) (i : Int) (hi : 0≤i) :
    frame x (23*n) (510+372*i+328)=(m i ^^ decide (n%2=1)) := by
  rw [h.higher _ _ (by omega),show 510+372*i+328-510=372*i+328 by omega,Hidden.read]

private theorem offCheck (a b d : Bool) : (a && b)=false →
    agree 510 (evolve (join 1 510 (gate a b) (Hidden.code d)) 46) (gate a b)=true ∧
    steady (gate a b) 20 46=true := by
  decide +revert +kernel

private theorem Start.reset (h : Start x m a b) (off : (a && b)=false) :
    Start (frame x 46) m a b := by
  have right : Has x (0+↑(510:Nat)) 372 (Hidden.code (m 0)) := by
    intro i hi
    rw [h.bank _ (by omega),show (0:Int)+↑(510:Nat)+↑i-510=372*0+↑i by omega]
    exact Hidden.block _ 0 _ hi
  constructor
  · exact (after (h.gate.append right) 46 (m:=510) (by decide)).replace
      (Nat.le_refl _) (offCheck a b (m 0) off).1
  intro j hj
  rw [h.higher _ j hj,Hidden.reset]

theorem Start.off (h : Start x m a b) (off : (a && b)=false) : Clock x 0 20 := by
  intro t
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases e : t<46
    · exact quiet h.gate (by decide) (offCheck a b false off).2 t e
    have prev := ih (t-46) (by omega) (h.reset off)
    rw [←add,show 46+(t-46)=t by omega,rail_eq (q:=20+t) (by omega)] at prev
    exact prev

set_option maxRecDepth 8192 in
private theorem onCheck :
    steady (gate true true) 20 210=true ∧
    agree 4 (evolve (gate true true) 210) 4=true := by
  decide +kernel

theorem Start.launch (h : Start x m a b) :
    Quiet x 0 20 210 ∧ Entry (frame x 210) 0 (a && b) := by
  by_cases off : (a && b)=false
  · have c := h.off off
    rw [off]
    exact ⟨fun s _ => c s,c.delay.aligned (by decide)⟩
  obtain ⟨rfl,rfl⟩ : a=true ∧ b=true := (show ∀ u v : Bool, (u && v)≠false → u=true ∧ v=true by decide) _ _ off
  exact ⟨quiet h.gate (by decide) onCheck.1,
    (after h.gate 210 (m:=4) (by decide)).replace (Nat.le_refl _) onCheck.2⟩

end Rule30.Quad.Glider
