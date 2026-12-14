import Rule30.QuickRelayData

/-!
A raw input at site 2 reaches site 55, then site 47, then returns
to a stationary selected instruction. Each stage works for either
choice at the preceding site. The two distant relays operate while
the entire original 32-cell region and everything to its left are
independent of the input and of both comparison choices.
-/
namespace Rule30.Quick.Dispatch.Feed.Relay
open Return (Safe start half)

def Prefix (u : Row) (x n : Nat) := ∃ y, u=start y ∧ Same u (start x) n
abbrev Loaded (u : Row) (v : Bool) := Prefix u (seed v) 757

def out (u : Row) (a : Bool) := putAt (run u 168) 55 a
def back (u : Row) (a b : Bool) := putAt (run (out u a) 80) 47 b

def path (u : Row) (a b : Bool) (t : Nat) :=
  if t<168 then run u t
  else if t<248 then run (out u a) (t-168) else run (back u a b) (t-248)

variable {u w : Row} {x n t : Nat} {v a b : Bool}

theorem Prefix.same (p : Prefix u x n) : Same u (start x) n := p.choose_spec.2

theorem Prefix.hit (h : Prefix u x n) (l : t+8≤n)
    (r : Safe x) (m : test x t b=true) : First u t b := by
  obtain ⟨y,rfl,e⟩ := h
  exact e.report l r m

theorem Prefix.change (h : Prefix u x n) (r : Safe x) (l : 7≤n) (k : Nat)
    (a : t≤n) (e : t%8=0) (b : Bool) :
    Prefix (putAt (run u t) (1+↑k) b) (set (half x t) k b) (n-t) := by
  obtain ⟨y,rfl,p⟩ := h
  have q := p.flow (t:=t) (k:=n-t) (by omega)
  rw [boundary (p.safe l r) e,boundary r e] at q
  rw [boundary (p.safe l r) e,patch]
  refine ⟨_,rfl,?_⟩
  rw [←patch,←patch]
  exact q.change _ _

theorem Loaded.outbound (h : Loaded u v) (a : Bool) :
    Prefix (out u a) (stage v a) 589 :=
  Prefix.change h (source v).1 (by decide) 54 (by decide : 168≤757) (by decide) a

theorem Loaded.inbound (h : Loaded u v) (a b : Bool) :
    Prefix (back u a b) (last v a b) 509 :=
  (Loaded.outbound h a).change (Relay.outbound v a).1 (by decide) 46
    (by decide : 80≤589) (by decide) b

theorem Loaded.send (h : Loaded u v) : run u 168 55=v := by
  rw [h.same.flow (by decide : 168+55≤757) 55 (by decide),
    boundary (source v).1 (by decide)]
  exact (source v).2.2.1

theorem Loaded.receive (h : Loaded u v) (a : Bool) : run (out u a) 80 47=a := by
  rw [(Loaded.outbound h a).same.flow (by decide : 80+47≤589) 47 (by decide),
    boundary (Relay.outbound v a).1 (by decide)]
  exact (Relay.outbound v a).2.2.1

theorem Loaded.ordinary (h : Loaded u v) : First u (date v v v) v :=
  h.hit (by have := bounds v v v;omega) (source v).1 (source v).2.1

theorem Loaded.changed (h : Loaded u v) (a : Bool) :
    First (out u a) (date v a a-168) a :=
  (Loaded.outbound h a).hit (by have := bounds v a a;omega)
    (Relay.outbound v a).1 (Relay.outbound v a).2.1

theorem Loaded.relayed (h : Loaded u v) (a b : Bool) :
    First (back u a b) (date v a b-248) b :=
  (Loaded.inbound h a b).hit (by have := bounds v a b;omega)
    (Relay.inbound v a b).1 (Relay.inbound v a b).2.1

theorem Loaded.first (h : Loaded u v) (a b : Bool) :
    (token b).fires (path u a b (date v a b)) ∧
    ∀ i, i<date v a b → ∀ c, ¬(token c).fires (path u a b i) := by
  have l := bounds v a b
  constructor
  · rw [path,if_neg (by omega),if_neg (by omega)]
    exact (Loaded.relayed h a b).token
  intro i hi c
  rw [path]
  split
  · exact (Loaded.ordinary h).earlier i (by have := bounds v v v;omega) c
  split
  · exact (Loaded.changed h a).earlier _ (by have := bounds v a a;omega) c
  exact (Loaded.relayed h a b).earlier _ (by omega) c

theorem Loaded.natural (h : Loaded u v) (t : Nat) : path u v v t=run u t := by
  have e : out u v=run u 168 := by
    rw [out,←Loaded.send h,putAt_same]
  have p : back u v v=run u 248 := by
    have q := Loaded.receive h v
    unfold back
    have eq := putAt_same (run (out u v) 80) 47
    rw [q] at eq
    rw [eq,e,←run_add]
  rw [path]
  split
  · rfl
  split
  · rw [e,←run_add,show 168+(t-168)=t by omega]
  rw [p,←run_add,show 248+(t-248)=t by omega]

theorem Loaded.storage (h : Loaded u v) : run u 248 47=v := by
  have e : out u v=run u 168 := by
    rw [out,←Loaded.send h,putAt_same]
  have p := Loaded.receive h v
  rwa [e,←run_add] at p

private theorem blind (h : Loaded u v) (a b : Bool) (t : Nat) (l : 144≤t) (r : t<280) :
    Same (path u a b t) (path (start (seed false)) false false t) 32 := by
  have ref : Loaded (start (seed false)) false := ⟨_,rfl,fun _ _ =>rfl⟩
  rw [path,path]
  by_cases lo : t<168
  · rw [if_pos lo,if_pos lo]
    exact (h.same.flow (by omega)).trans
      (compare (source v).1 (source false).1 (k:=144) (n:=24) (source v).2.2.2 t l lo)
  rw [if_neg lo,if_neg lo]
  by_cases mid : t<248
  · rw [if_pos mid,if_pos mid]
    exact ((Loaded.outbound h a).same.flow (by omega)).trans
      ((compare (Relay.outbound v a).1 (outbound false false).1 (k:=0) (n:=80)
        (Relay.outbound v a).2.2.2 (t-168) (by omega) (by omega)).trans
        ((Loaded.outbound ref false).same.flow (by omega)).symm)
  rw [if_neg mid,if_neg mid]
  exact ((Loaded.inbound h a b).same.flow (by omega)).trans
    ((compare (Relay.inbound v a b).1 (inbound false false false).1 (k:=0) (n:=32)
      (Relay.inbound v a b).2.2 (t-248) (by omega) (by omega)).trans
      ((Loaded.inbound ref false false).same.flow (by omega)).symm)

theorem independent {p : Bool} (h : Loaded u v) (g : Loaded w p) (a b c d : Bool)
    (t : Nat) (l : 144≤t) (r : t<280) (i : Int) (e : i≤32) :
    path u a b t i=path w c d t i :=
  ((blind h a b t l r).trans (blind g c d t l r).symm) i e

theorem still {p : Bool} (h : Loaded u v) (g : Loaded w p)
    (t : Nat) (l : 144≤t) (r : t<280) (i : Int) (e : i≤32) :
    run u t i=run w t i := by
  rw [←Loaded.natural h,←Loaded.natural g]
  exact independent h g _ _ _ _ _ l r _ e

end Rule30.Quick.Dispatch.Feed.Relay
