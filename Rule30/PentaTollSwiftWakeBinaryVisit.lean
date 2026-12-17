import Rule30.PentaTollSwiftWakeBinaryAlarm

/-!
A continuous one-visit test, with any fixed visit index. Two edge
readings identify the unique hold. The third raw bit then gives
overflow. The repeating two-site version moves by at most two
cells per tick.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
set_option Elab.async false
set_option maxHeartbeats 1700000

def glide (n t : Nat) : Int := ↑t-if t<block n+5 then 1 else 2
def once (x : Row) (n t : Nat) :=
  0<t ∧ detector (run x t) (glide n t) ∧ run x (t-1) (glide n (t-1)+13)=false

theorem speed (n t : Nat) :
    glide n (t+1)=glide n t ∨ glide n (t+1)=glide n t+1 := by
  unfold glide;split <;> split <;> omega

theorem speeds (t : Nat) : path t≤path (t+1) ∧ path (t+1)≤path t+2 := by
  unfold path;split <;> split <;> omega

theorem single (a b d e : Bool) (n t : Nat) :
    once (seed a b d e) n t ↔ t=block n+5 ∧
    4≤(2*a.toNat+d.toNat)+(2*b.toNat+e.toNat) := by
  have f : ∀ a b d e : Bool,(code a b d e).testBit 0=true := by decide +kernel
  have g := edge (beginning a b d e) (f _ _ _ _) (t-1)
  have v : ∀ t,run (seed a b d e) t ((↑t:Int)-1+13)=false :=
    fun r => Stream.clearAfter (clear _ _ _ _) r _ (by omega)
  by_cases u : t=block n+5
  · have h : glide n t=path t := by
      rw [glide,path,if_neg (by omega),if_pos (by unfold block at *;omega)]
    have q : run (seed a b d e) (t-1) (glide n (t-1)+13)=false := by
      rw [glide,if_pos (by omega),v]
    rw [once,h,q,←alarm,overflow]
    simp [u,show (block n+5)%256=5 by unfold block;omega]
  by_cases j : t<block n+5
  · have q : run (seed a b d e) t (glide n t+13)=false := by rw [glide,if_pos j,v]
    simp only [once,detector,q]
    simp [u]
  have h : glide n (t-1)+13=11+↑(t-1:Nat) := by rw [glide,if_neg (by omega)];omega
  rw [once,h,g]
  simp [u]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
