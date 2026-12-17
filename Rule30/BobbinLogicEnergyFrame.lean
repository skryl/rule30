import Rule30.BobbinLogicEnergyNormal
import Rule30.BobbinLogicEnergyReset

/-! The output high can come from the original data. The surrounding
controllers both disappear. The same frame works for any multiplicity
of that segment on a genuine, autonomous sweep trajectory. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

theorem hold (n : Nat) : below [0] (rep [0] n)=[0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,Action.below.append]
    exact ih

theorem pad (n : Nat) (d : Digit) :
    ∃s : Tape,s.length=n+3 ∧ below [4] s=[d] := by
  refine ⟨[0,4]++rep [0] n++[d],?_,?_⟩
  · have l : (rep [0] n).length=n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [rep,List.length_append,List.length_singleton,ih,Nat.add_comm]
    simp [l]
  rw [Action.below.append,Action.below.append,show below [4] [0,4]=[0] by rfl,hold]
  exact (show ∀i : Digit,below [0] [i]=[i] by decide) d

theorem emit (w : Tape) (k n : Nat) (d : Digit) (h : 0<mass w) (b : mass w<5^k)
    (g : (36*k+35)*mass w+3≤n) :
    ∃s : Tape,s.length=n ∧ below w s=[d] := by
  obtain ⟨s,l,e⟩ := normalize w k h b
  obtain ⟨t,r,c⟩ := pad (n-s.length-3) d
  exact ⟨s++t,by rw [List.length_append,r];omega,by rw [Action.below.append,e,c]⟩

def Framed (p w a b v : Tape) :=
  ∃s,Sends p a s [] ∧ below w s=v ∧ Sends (act w s) b p [] ∧
    a.length+b.length≤120*((p.length+1)/2)^3

theorem Framed.correct {p w a b v : Tape} (h : Framed p w a b v) :
    Sends p (a++w++b) p v := by
  obtain ⟨s,f,e,g,_⟩ := h
  have c := (f.join (show Sends s w (act w s) v from ⟨rfl,e⟩)).join g
  rwa [List.nil_append,List.append_nil] at c

theorem frame (p w s : Tape) (l : s.length=p.length) :
    ∃a b,Framed p w a b (below w s) := by
  have d : (act w s).length=p.length := (Action.length ..).trans l
  have f := Recover.cost p s [] l.symm
  have g := Recover.cost (act w s) p [] d
  rw [d] at g
  refine ⟨Recover.code p s [],Recover.code (act w s) p [],s,
    Recover.realizes p s [] l.symm,rfl,Recover.realizes (act w s) p [] d,?_⟩
  exact Nat.le_trans (Nat.add_le_add f g)
    ((show ∀m : Nat,60*m+5*([] : Tape).length+(60*m+5*([] : Tape).length)≤120*m
       from fun m => by simp;omega) _)

def still (p : Digit) (n : Nat) := List.replicate n p

theorem still.closes (p : Digit) (n : Nat) : p::still p n=still p n++[p] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [still,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons _) ih

theorem copies (p : Digit) (w : Tape) (k n : Nat) (d : Digit) (h : 0<mass w)
    (b : mass w<5^k) (g : (36*k+35)*mass w+3≤n) :
    ∃a b,Framed (still p n) w a b [d] ∧
      ∀r,turns ⟨p,rep (a++w++b) r⟩ n=⟨p,rep [d] r⟩ := by
  obtain ⟨s,l,e⟩ := emit w k n d h b g
  have c : (still p n).length=n := List.length_replicate
  obtain ⟨a,b,f⟩ := frame (still p n) w s (l.trans c.symm)
  rw [e] at f
  refine ⟨a,b,f,?_⟩
  intro r
  obtain ⟨u,v⟩ := Scale.copies f.correct r
  have j := Scale.closes (a:=rep (a++w++b) r) (i:=still p n) (p:=p) (q:=p)
    (by rw [u,still.closes])
  rwa [c,v] at j

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
