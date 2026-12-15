import Rule30.ForwardLoomSeamQuiet

/-! Even on a permanently quiet Seam run, an adjacent pair
farther east cannot be time-periodic from tick zero. -/
namespace Rule30.ForwardLoom.Strip
open Seam
open Watched (alarm)
open Watched.Control

theorem earlySix (w : Word) : run (seed w) 6 0=true := by
  obtain ⟨r,g,u⟩ := Prefix.ready (u:=[]) .empty w
  let s := true::true::(op 3++op 3++op 3++stay w)
  have f : run (seed w) 4=cell (arg w::true::s) r := u.eq
  have a (c : Bool) (t : Word) (r : Nat) (z : c=false→r.testBit 0=false) :
      run (cell (c::t) r) 1=cell t (Watched.tick c r) := Watched.Control.one _ _ _ z
  rw [show 6=4+1+1 by decide,run_add,run_add _ 4,f,
    a _ _ _ (fun _ => g.bits.1),a _ _ _ (by simp)]
  rfl

theorem lateSix (w : Word) (g : first false w=none) (k : Nat) :
    run (seed w) (total w+10*k+6) 0=false := by
  obtain ⟨r,h,f⟩ := state_at g k
  rw [run_add,f.eq]
  have z : r.testBit 0=false := by
    have a := payload h
    change [false,r.testBit 0,r.testBit 1,r.testBit 2]=[false,false,false,true] at a
    exact (List.cons.inj (List.cons.inj a).2).1
  have a : launch [] r=cell (op 5++op 3) r := by
    rw [launch,Watched.Control.expose];rfl
  rw [a,cutSix r z];rfl

theorem no_wall {a : Int} {n d p : Nat} (w : Word) (f : first false w=none)
    (g : 0<d) (v : 0<p) (a₀ : 0≤a)
    (l : a+↑(total w*p+6 : Nat)≤↑(n*d : Nat)) :
    ¬Stock (seed w) a d n p 0 := by
  intro h
  have t := h.back g (by omega) (total w) 6 0 (by omega) (by omega) (by omega)
  have u := lateSix w f (2*(w.length+1)*(p-1))
  rw [show total w+10*(2*(w.length+1)*(p-1))=total w*p by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    change total w+total w*(p-1)=total w*p
    rw [Nat.add_comm,←Nat.mul_succ,show (p-1).succ=p by omega]] at u
  rw [Nat.mul_zero,Int.natCast_zero,Int.sub_zero,earlySix] at t
  exact Bool.false_ne_true (u.symm.trans t)

end Rule30.ForwardLoom.Strip
