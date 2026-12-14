import Rule30.Quad.ReachMask

/-!
For each actual read there is a way to pass a single difference at
site 5 to the sensor. The last four to six ticks run freely. The
entire controlling half-line, including the marker, is unchanged
at the final tick. The bit at site 1 is the opposite of the sample.
-/
namespace Rule30.Quad.Reach.Test
open Station (Ready)
open Compact (processor drive AtRead)
open Packet (Has)

variable {x : Row} {b : Bool} {s t u n j a : Nat} {p q : Int}

def Into (x : Row) (s : Nat) (p : Int) (t : Nat) :=
  ∃ z, Goes x s (flip (run x s) p) t z ∧ AtRead z ∧ z 1≠run x t 1

theorem Into.back (d : Into x u q t)
    (e : Goes x s (flip (run x s) p) u (flip (run x u) q)) :
    Into x s p t := by
  obtain ⟨z,h,b,f⟩ := d
  exact ⟨z,e.thenTest h,b,f⟩

theorem Into.delay (d : Into (run x u) s p t) : Into x (u+s) p (u+t) := by
  obtain ⟨z,h,b,f⟩ := d
  exact ⟨z,by rw [run_add];exact h.delay,b,by rw [run_add];exact f⟩

private theorem shielded (h : Ready x processor b) (t j : Nat)
    (lower : 2≤t) (pos : 1≤j) (i : Nat) (hi : t+i≤8) :
    ∀ k≤0, run (flip (run x (27+t)) j) i k=run x (27+t+i) k := by
  induction i with
  | zero =>
    intro k hk
    rw [run,flip,if_neg (by omega),Nat.add_zero]
  | succ i ih =>
    intro k hk
    rw [run,show 27+t+(i+1)=27+t+i+1 by omega,run,step,step,
      ih (by omega) _ (by omega),ih (by omega) k hk]
    by_cases e : k=0
    · subst k
      rw [high h _ (by omega) (by omega),localRule,localRule,Bool.true_or,Bool.true_or]
    rw [ih (by omega) _ (by omega)]

theorem final (h : Ready x processor b) (w : Has (run x 27) 1 9 a)
    (lower : 2≤t) (upper : t≤8) (pos : 1≤j) (ok : hit a t j) :
    Into x (27+t) j 35 := by
  let y := flip (run x (27+t)) j
  let z := run y (8-t)
  have time : 27+t+(8-t)=35 := by omega
  refine ⟨z,by rw [←time];exact Goes.wait x (27+t) y (8-t),?_,?_⟩
  · intro i
    change run (flip (run x (27+t)) j) (8-t) (0-↑i)=_
    rw [shielded h _ _ lower pos _ (by omega) _ (by omega),time]
    exact untouched h i
  have pre : Has y 1 (9-t) ((drive a 252 t) ^^^ 2^(j-1)) := by
    intro i hi
    rw [Nat.testBit_xor,(body h w upper) i hi,Nat.testBit_two_pow]
    unfold y
    rw [flip]
    by_cases e : 1+↑i=(j:Int)
    · rw [if_pos e,show i=j-1 by omega];simp
    simp [e,show j-1≠i by omega,show i≠j-1 by omega]
  have control (i : Nat) (hi : i<8-t) : run y i 0=(63:Nat).testBit i := by
    have k : ∀ i : Fin 6, (63:Nat).testBit i.val=true := by decide
    rw [k ⟨i,by omega⟩]
    exact (shielded h t j lower pos i (by omega) 0 (by decide)).trans
      (high h _ (by omega) (by omega))
  have v : (drive ((drive a 252 t) ^^^ 2^(j-1)) 63 (8-t)).testBit 0=z 1 := by
    simpa [z] using run_prefix pre control (by omega) 0 (by omega)
  have orig : (drive a 252 8).testBit 0=run x 35 1 := by
    simpa using body h w (show 8≤8 by decide) 0 (by decide)
  rwa [hit,v,orig] at ok

theorem left (lo : 2≤p) (off : run x s p=false) :
    Goes x s (flip (run x s) (p+1)) (s+1) (flip (run x (s+1)) p) := by
  apply pass (by omega) (by omega) (by omega) (by omega)
  rw [show s+1-s=1 by omega,run,run,run,step,step]
  simp [flip,off,localRule,show p-1≠p+1 by omega,show p≠p+1 by omega]

theorem right (x : Row) (s : Nat) (p : Int) (lo : 3≤p) :
    Goes x s (flip (run x s) p) (s+1) (flip (run x (s+1)) (p+1)) := by
  apply pass (by omega) (by omega) (by omega) (by omega)
  have e := (straight x s p (show s≤s+1 by omega)).1
  rwa [show p+↑(s+1)-↑s=p+1 by omega] at e

theorem receiver (h : Ready x processor b) : ∃ s, 27≤s ∧ s≤31 ∧ Into x s 5 35 := by
  obtain ⟨a,w,d⟩ := possibilities h
  have openAt (i k : Nat) (e : clear a i k) (hk : 1≤k) (hi : i+k≤9) :
      run x (27+i) k=false := by
    rw [clear,(body h w (by omega : i≤8)) (k-1) (by omega),
      show (1:Int)+↑(k-1)=↑k by omega] at e
    exact e
  rcases d with e|⟨c,e⟩|⟨c,d,e⟩|⟨c,d,f,e⟩|⟨c,e⟩
  · exact ⟨31,by decide,by decide,final h w (by decide) (by decide) (by decide) e⟩
  · have q := final h w (by decide) (by decide) (by decide) e
    exact ⟨30,by decide,by decide,q.back (left (by decide) (openAt 3 4 c (by decide) (by decide)))⟩
  · have q := final h w (by decide) (by decide) (by decide) e
    have z := q.back (right x 29 3 (by decide))
    have p := z.back (left (by decide) (openAt 1 3 d (by decide) (by decide)))
    exact ⟨27,by decide,by decide,p.back (left (by decide) (openAt 0 4 c (by decide) (by decide)))⟩
  · have q := final h w (by decide) (by decide) (by decide) e
    have z := q.back (left (by decide) (openAt 2 2 f (by decide) (by decide)))
    have p := z.back (left (by decide) (openAt 1 3 d (by decide) (by decide)))
    exact ⟨27,by decide,by decide,p.back (left (by decide) (openAt 0 4 c (by decide) (by decide)))⟩
  have q := final h w (by decide) (by decide) (by decide) e
  exact ⟨28,by decide,by decide,q.back (left (by decide) (openAt 1 4 c (by decide) (by decide)))⟩

end Rule30.Quad.Reach.Test
