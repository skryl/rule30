import Rule30.CompassField

/-!
All four commands return a fresh count of one and leave the
prescribed continuation in exactly the same physical position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler
open Motion (Tape Left)
open FiniteDriver (Machine)

def Command.machine (o : Command) :=
  (Machine.delay o.header 657).comp
    ((Driver.rewind o.low o.high 953).comp (Driver.armCode.comp (Driver.nandCode false)))

theorem Command.delayed (o : Command) : o.machine.delayed :=
  (Machine.delay_pos _ (by decide : 0<657)).comp _

theorem Command.machine_ok (o : Command) (w : Tape) : o.machine.run w=o.load w := by
  let z := contact false w
  have r := Driver.realize (o.lead z) (arm z) 953 (fun i => by rw [Command.lead])
  rw [show o.lead z 1=o.low by rw [Command.lead],
    show o.lead z 0=o.high by rw [Command.lead]] at r
  rw [Command.machine,Machine.combine,Machine.combine,Machine.combine,Driver.arm_ok,Driver.nand_ok]
  change _ = o.tile z
  rw [show contact false w=z by rfl,r]
  funext i
  rw [Machine.delay_ok,Command.tile]

variable {o : Command} {w : Tape} {x : Row}

theorem Active.install (h : Active o w x) {t : Nat} (le : t≤953) (n : Nat) :
    frame x t (-658-n)=o.lead w (n+2) t := by
  induction t generalizing n with
  | zero =>
    rw [origin,show (-658:Int)-n= -1-↑(657+n:Nat) by omega,h.2,Command.tile,
      if_neg (by omega),show 657+n-657=n by omega]
  | succ t ih =>
    have prev (j : Nat) : frame x t (-656-j)=o.lead w j t := by
      match j with
      | 0 => exact (h.neighbors t (by omega)).1
      | 1 => exact (h.neighbors t (by omega)).2
      | j+2 =>
        rw [show (-656:Int)-↑(j+2:Nat)= -658-j by omega]
        exact ih (by omega) j
    rw [add,tick,ih (by omega),show (-658:Int)-n+1= -656-↑(n+1:Nat) by omega,
      show (-658:Int)-n+2= -656-n by omega,prev,prev]
    conv => rhs;rw [Command.lead,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [Command.lead]

theorem Active.left (h : Active o w x) :
    Left (run x 953) 295 (arm w) := by
  intro i
  have e := h.install (t:=953) (Nat.le_refl _) i
  rw [Command.lead,Dispatch.makeColumn.end_at,frame,
      show (-658:Int)-i+↑(953:Nat)=295-i by omega] at e
  exact e

theorem Active.record (h : Active o w x) :
    Ready (o.result (Wake.signal x)).toNat w (shift (run x 1791) 147) := by
  have e := boot (j:=296) h.left
  rw [h.table.2.2.2,resumed,← run_add] at e
  exact e

theorem Active.reset (h : Active o (contact false w) x) : Ready 1 w (run x 2634) := by
  rw [show 2634=1791+843 by decide,run_add]
  exact launch h.record

theorem Active.compare (h : Active o (contact false wire) x) :
    run x 953=applyBit
      (applyBit (run (twin x) 953) 297 (run (twin x) 953 297 ^^ o.replace))
      296 (o.result (Wake.signal (twin x))) := by
  funext j
  rw [applyBit]
  by_cases e : j=296
  · rw [if_pos e,e,h.table.2.2.2,h.signal]
  rw [if_neg e,applyBit]
  by_cases p : j=297
  · rw [if_pos p,p]
    exact h.high 953
  rw [if_neg p]
  by_cases a : j<296
  · have v := h.left (295-j).toNat
    have r := h.fresh.first (295-j).toNat
    rw [show (295:Int)-↑(295-j).toNat=j by omega] at v r
    exact v.trans r.symm
  have v := Ruler.same (a:= -655) h.same 953 (j-953) (by omega)
  rwa [frame,frame,show j-953+↑(953:Nat)=j by omega] at v

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
