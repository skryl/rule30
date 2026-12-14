import Rule30.WatchStagger

/-!
Only three physical sites vary with the three inputs. The first
chooses an immediate count decrement or a one-pass postponement.
The other two set both digits of the moving register.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

def load (a b c : Bool) :=
  32254866 ||| a.toNat ||| (b.toNat <<< 2) ||| (c.toNat <<< 15)

def Has (x : Nat) (a b c : Bool) := x%2^187=load a b c

def acquired (x : Nat) := go 80 (pack 8 x)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 6000 in
private theorem table : ∀ a b c : Bool,
    let x := load a b c
    x<2^187 ∧ x.testBit 0=a ∧ x.testBit 2=b ∧ x.testBit 15=c ∧
      x%4096≠1992 ∧ (a=false → (act 2 x).testBit 0=true) ∧
      safe 80 (pack 8 x)=true ∧ acquired x%2^43=pattern a (!b) (!c) := by decide +kernel

theorem encode (a b c : Bool) (extra : Nat) :
    Has (load a b c+2^187*extra) a b c := by
  have e := (table a b c).1
  unfold Has
  omega

private theorem extend {x y n : Nat} (h : Match x y n) :
    Match (block x) (block y) (12+n) := by
  intro i hi
  by_cases s : i<12
  · have j (z : Nat) : Match (block z) 1992 12 := Match.same (by unfold block;omega)
    exact (j x _ s).trans (j y _ s).symm
  obtain ⟨j,rfl⟩ : ∃j,i=12+j := ⟨i-12,by omega⟩
  have e (z : Nat) : (block z).testBit (12+j)=z.testBit j := by
    rw [←Nat.testBit_shiftRight]
    exact congrArg (fun u => Nat.testBit u j) (extract 1 z)
  rw [e,e,h _ (by omega)]

private theorem extendMany {x y n : Nat} (h : Match x y n) (k : Nat) :
    Match (pack k x) (pack k y) (12*k+n) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.zero_add];exact h
  | succ k ih =>
    rw [pack,pack,show 12*(k+1)+n=12+(12*k+n) by omega]
    exact extend ih

variable {x : Nat} {a b c : Bool}

theorem Has.bits (h : Has x a b c) :
    x.testBit 0=a ∧ x.testBit 2=b ∧ x.testBit 15=c ∧
      x%4096≠1992 ∧ (a=false → (act 2 x).testBit 0=true) := by
  obtain ⟨_,p,q,r,s,t,_⟩ := table a b c
  have m := Match.same (n:=187) h
  rw [m 0 (by decide),m 2 (by decide),m 15 (by decide),
    show 4096=2^12 by decide,(m.restrict (show 12≤187 by decide)).clip,
    (act_match 2 (m.restrict (show 1+2+1≤187 by decide))) 0 (by decide)]
  exact ⟨p,q,r,s,t⟩

theorem Has.begin (h : Has x a b c) :
    safe 80 (pack 8 x)=true ∧ Word (acquired x) a (!b) (!c) := by
  obtain ⟨_,_,_,_,_,_,p,t⟩ := table a b c
  have m : Match (pack 8 x) (pack 8 (load a b c)) (43+(plan (commands 80)).length) := by
    rw [time]
    exact extendMany (Match.same (n:=187) h) 8
  obtain ⟨u,v⟩ := Replay.transfer _ m
  exact ⟨u.trans p,v.clip.trans t⟩

theorem Has.drain (h : Has x a b c) (n k : Nat) :
    safe (10*(n+8)) (pack (k+n+8) x)=true ∧
    go (10*(n+8)) (pack (k+n+8) x)=pack k (after (acquired x) n) := by
  obtain ⟨p,t⟩ := h.begin
  have m := through p (k+n)
  rw [combine (k+n) 8,show 10*(n+8)=80+10*n by omega,
    (combined _ _ _).1,(combined _ _ _).2,m.1,m.2,Bool.true_and]
  exact t.drain _ _

end Rule30.Watched.Control.Twelve.Stagger
