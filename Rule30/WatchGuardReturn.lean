import Rule30.WatchRail

/-!
A final register can be returned to a stationary detector. The
number of twelve-cell blocks is chosen from the elapsed time alone.
The same blocks certify silence during all the earlier work.
-/
namespace Rule30.Watched.Control.Twelve.Guard

open Store FeedRail

def payload (w : Nat) := 1+4*w
def countFor (t : Nat) := 2*((t+2)/3)+2
def distance (t : Nat) := 12*countFor t+1
def body (t w : Nat) := pack (countFor t) (payload w)
def rail (t : Nat) (cs : List Nat) :=
  FeedRail.insert (distance t) (body t 0) (tape (program (countFor t) cs))
def returned (t w : Nat) := register (after (payload w) (countFor t))
def deadline (t : Nat) := t+(30*countFor t+30)

private theorem low {w : Nat} {q : Bool} (h : Held w q) :
    payload w%2^9=(if q then 213 else 329) := by
  have a : ∀ v∈zone, v%128=(if v.testBit 0 then 53 else 82) := by decide +kernel
  have b := a _ h.lock
  rw [←initial w 12 0 (by decide),h.value] at b
  unfold payload
  cases q <;> simp at b ⊢ <;> omega

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 6000 in
private theorem selection : ∀ q : Bool,
    Fifteen.Short.check 3 8 (fun x => select x==q) (plan (commands 10))
      ⟨21,[block (if q then 213 else 329)]⟩=true := by decide +kernel

private theorem odd (w : Nat) : (payload w).testBit 0=true := by
  simpa using (show payload w%2=1 by unfold payload;omega)

theorem carries {w : Nat} {q : Bool} (h : Held w q) (t : Nat) :
    Tag (after (payload w) (countFor t)) q := by
  have a : Quarter.Prefix.has ⟨21,[block (if q then 213 else 329)]⟩ (block (payload w)) := by
    change block (payload w)%2^21∈[block (if q then 213 else 329)]
    rw [List.mem_singleton,←low h];unfold block;omega
  have u : select (move (payload w)%2^8)=q :=
    beq_iff_eq.mp (Fifteen.Short.sound _ a (selection q)).2
  rw [select,←initial _ 8 6 (by decide),←initial _ 8 7 (by decide)] at u
  have p := settles (odd w)
  rw [select,u] at p
  have k := p.after (2*((t+2)/3))
  rw [show phase q (2*((t+2)/3))=q by
    unfold phase
    rw [decide_eq_false (by omega : ¬2*((t+2)/3)%2=1),Bool.xor_false]] at k
  exact k

private theorem guard_match (t w : Nat) : Match (body t w) (body t 0) (distance t) := by
  have e (d : Nat) : Match (pack d (payload w)) (pack d (payload 0)) (12*d+1) := by
    intro j hj
    by_cases lt : j<12*d
    · have f (z : Nat) : (pack d z).testBit j=(1992:Nat).testBit (j%12) := by
        have k : Match (pack d z >>> (12*(j/12))) 1992 12 :=
          Match.same (count d z (by omega))
        have u := k (j%12) (by omega)
        rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at u
        exact u
      rw [f,f]
    rw [show j=12*d+0 by omega,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,
      extract,extract,odd,odd]
  exact e _

theorem place (t w : Nat) (cs : List Nat) :
    shift (distance t) (build (rail t cs) (w <<< 1)) =
      start (countFor t) (countFor t) (payload w) cs := by
  have b : body t w >>> distance t=w <<< 1 := by
    rw [body,distance,Nat.shiftRight_add,extract,payload,Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq];omega
  exact FeedRail.place _ (guard_match _ _) b

theorem finish {s : Row} {t w : Nat} {q : Bool} {cs : List Nat}
    (h : Held w q) (a : run s t=shift (distance t) (build (rail t cs) (w <<< 1))) :
    Held (returned t w) q ∧ Gap s (deadline t) (input cs (returned t w)) := by
  rw [place] at a
  have b : Gap s t (start (countFor t) (countFor t) (payload w) cs) :=
    buffered (d:=countFor t) (by unfold countFor;omega) a
  obtain ⟨u,v⟩ := equal (carries h t) (odd w) cs
  exact ⟨u,b.trans v⟩

theorem shield {t w : Nat} {q : Bool} (h : Held w q) (cs : List Nat)
    (source : Rail → Row) (a : ∀ p, run (source p) t=build p (w <<< 1)) :
    let s := shift (distance t) (source (rail t cs))
    Held (returned t w) q ∧ Gap s (deadline t) (input cs (returned t w)) := by
  apply finish h
  rw [moved,a]

end Rule30.Watched.Control.Twelve.Guard
