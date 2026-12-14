import Rule30.WatchPair

/-!
For each of the four digit pairs, changing one cell switches the
upper digit class within five crossings. The lower digit is the same
in both words by then. These facts hold for every upper suffix.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store

def address (u v : Bool) := if u then if v then 26 else 24 else if v then 9 else 7

def perturb (x : Nat) (u v : Bool) := x ^^^ 2^(address u v)

private def layer (u v : Bool) (n : Nat) : List Nat :=
  match u,v,n with
  | false,false,0 => [0x90e240737d7]
  | false,false,1 => [0x13e0d246353f,0xbe0d246353f]
  | false,false,2 => [0x169c04073757,0x41c04073757]
  | false,false,3 => [0x640c57c353f,0xc40c57c353f]
  | false,false,4 => [0x175450073757,0xb5450073757]
  | true,false,0 => [0x140c47c353f]
  | true,false,1 => [0x1a0e24073757]
  | true,false,2 => [0x140c57c353f]
  | true,false,3 => [0xb5450073757]
  | true,false,4 => [0x1045997c353f]
  | false,true,0 => [0xb5450073557]
  | false,true,1 => [0x18f87346353f,0x8f87346353f]
  | false,true,2 => [0x1a5450073757]
  | false,true,3 => [0x1045997c353f]
  | false,true,4 => [0x90e24073757]
  | true,true,0 => [0x10459d7c353f]
  | true,true,1 => [0x1d1450073757,0xd1450073757]
  | true,true,2 => [0x1045997c353f]
  | true,true,3 => [0x90e24073757]
  | true,true,4 => [0x140c57c353f]
  | _,_,_ => [pattern (!u) (!(v ^^ u))]

private def certificate (u v : Bool) (i : Fin 5) :=
  ∀ w∈layer u v i.val,
    Banks.check 57 (fun z => (layer u v (i.val+1)).contains (go 4 z%2^45)) (plan (commands 6))
      [block w]=true

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 12000 in
private theorem table (u v : Bool) (i : Fin 5) : certificate u v i := by
  have e : ∀ a b : Bool, ∀ j : Fin 5, certificate a b j := by
    unfold certificate
    decide
  exact e u v i

variable {x : Nat} {u v : Bool}

private theorem step {n : Nat} (p : n<5) (h : x%2^45∈layer u v n) :
    move x%2^45∈layer u v (n+1) := by
  have f : block x%2^57∈[block (x%2^45)] := by
    rw [List.mem_singleton]
    unfold block
    omega
  have k := (certified _ (by decide) f (table u v ⟨n,p⟩ _ h)).2
  have j := initial (go 6 (block x)) (45+(plan (commands 4)).length)
  rw [time] at j
  have l : Match (go 4 (go 6 (block x))) (go 4 (go 6 (block x)%2^57)) 45 :=
    (Replay.transfer (commands 4) j).2
  rw [move,(combined 6 4 _).2,l.clip]
  simpa [go] using k

theorem after_add (x n m : Nat) : after x (n+m)=after (after x n) m := by
  induction n generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add];exact ih (move x)

theorem restore (h : Word x u v) :
    Word (after (perturb x u v) 5) (!u) (!(v ^^ u)) := by
  have a : ∀ i, i≤5 → after (perturb x u v) i%2^45∈layer u v i := by
    intro i
    induction i with
    | zero =>
      intro _
      have b : Match (perturb x u v) (perturb (pattern u v) u v) 45 := by
        intro j hj
        rw [perturb,perturb,Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=45) h j hj]
      change perturb x u v%2^45∈layer u v 0
      rw [b.clip]
      cases u <;> cases v <;> decide
    | succ i ih =>
      intro p
      rw [after_add]
      exact step (by omega) (ih (by omega))
  have e : layer u v 5=[pattern (!u) (!(v ^^ u))] := by cases u <;> cases v <;> rfl
  have k := a 5 (by decide)
  rw [e] at k
  exact List.mem_singleton.mp k

theorem opposed (h : Word x u v) (n : Nat) :
    Word (after x (5+n)) (first u (5+n)) (second u v (5+n)) ∧
    Word (after (perturb x u v) (5+n)) (first u (5+n)) (!second u v (5+n)) := by
  refine ⟨h.advance _,?_⟩
  have a : first u (5+n)=first (!u) n := by cases u <;> simp [first] <;> omega
  have b : (!second u v (5+n))=second (!u) (!(v ^^ u)) n := by
    apply Bool.eq_iff_iff.mpr
    cases u <;> cases v <;> simp [second] <;> omega
  rw [a,b,after_add]
  exact (restore h).advance n

end Rule30.Watched.Control.Twelve.Quarter
