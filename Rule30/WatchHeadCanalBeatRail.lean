import Rule30.WatchHeadCanalBeat

/-! Four arbitrary control bits require 46 cells of extra width.
One periodic exterior works for every list of length divisible by four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)

def Match (r : Rail) (k q p : Nat) := ∀ i, r (k+i)=floor q (p+i)

private theorem lift {r : Rail} {k q p : Nat} (h : Match r k (q+1) p)
    (n : Nat) (c : Bool × Bool) :
    pairs r c (k+n)=pairs (fun i => floor (q+1) (p+i)) (pairs r c k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,pairs,ih,h n,pairs]

theorem grow {r : Rail} {k q p d : Nat} (h : Match r k (q+1) p)
    (e : ∀ c, pairs (fun i => floor (q+1) (p+i)) c d=field q (p+d)) (b : Bool) :
    Match (shove r b) (k+d) q (p+d) := by
  have go (i : Nat) : pairs r (b,false) (k+d+i)=field q (p+d+i) := by
    induction i with
    | zero => rw [Nat.add_zero,Nat.add_zero,lift h,e]
    | succ i ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,pairs,ih,back,
        Nat.add_assoc k,Nat.add_assoc p,h (d+i)]
  exact fun i => congrArg Prod.fst (go i)

theorem span {r : Rail} {k : Nat} (h : Match r k 0 1) (a b c d : Bool) :
    Match (shove (shove (shove (shove r d) c) b) a) (k+46) 0 1 := by
  have e := grow (q:=11) (d:=4) (p:=1) (r:=r) (k:=k) h (by
    rintro ⟨u,v⟩;cases u <;> cases v <;> decide +kernel) d
  have f := grow (q:=10) (d:=4) e (by
    rintro ⟨u,v⟩;cases u <;> cases v <;> decide +kernel) c
  have g := grow (q:=9) (d:=6) f (by
    rintro ⟨u,v⟩;cases u <;> cases v <;> decide +kernel) b
  have t := grow (q:=8) (d:=32) g (by
    rintro ⟨u,v⟩;cases u <;> cases v <;> decide +kernel) a
  intro i
  exact (t i).trans (congrArg Prod.fst (jump 8 i))

def prepare : List Bool → Rail
  | [] => floor 0
  | c::cs => shove (prepare cs) c

theorem fixed (cs : List Bool) (h : cs.length%4=0) :
    Match (prepare cs) (1+46*(cs.length/4)) 0 1 := by
  match cs with
  | [] => exact fun _ => rfl
  | [a] | [a,b] | [a,b,c] => simp at h
  | a::b::c::d::xs =>
    simp only [List.length_cons] at *
    have ih := fixed xs (by omega)
    rw [show 1+46*((xs.length+1+1+1+1)/4)=1+46*(xs.length/4)+46 by omega]
    exact span ih a b c d
termination_by cs.length

def wall : Period :=
  ⟨List.ofFn fun i : Fin 138 => floor 0 (1+i.val), by rw [List.length_ofFn];omega⟩

theorem wall_read (i : Nat) : wall.read i=floor 0 (1+i) := by
  have e (n : Nat) : column (1+n%138)=column (1+n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n<138
      · rw [Nat.mod_eq_of_lt h]
      rw [show n%138=(n-138)%138 by omega,ih _ (by omega),
        ←period (n-138),show 1+(n-138)+138=1+n by omega]
  simp only [wall,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,floor,field,e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
