// CNF for: 3-colour the cells (x,y), x+y<=n, with no monochromatic corner
// {(x,y),(x+k,y),(x,y+k)}, k>=1, x+y+k<=n  (symmetric HJ(3,3) instance, arXiv:2607.02226).
// usage: gen n > f.cnf     variables: var(x,y,c) = 3*id(x,y)+c+1
#include <cstdio>
#include <cstdlib>
#include <vector>
int n; std::vector<std::vector<int>> id;
int v(int x,int y,int c){return 3*id[x][y]+c+1;}
int main(int argc,char**argv){
  n=atoi(argv[1]); int cells=0; id.assign(n+1,std::vector<int>(n+1,-1));
  for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++)id[x][y]=cells++;
  long triples=0; for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++)for(int k=1;x+y+k<=n;k++)triples++;
  printf("c cells %d triples %ld\np cnf %d %ld\n",cells,triples,3*cells,cells+3*triples+1);
  for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++)printf("%d %d %d 0\n",v(x,y,0),v(x,y,1),v(x,y,2));
  for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++)for(int k=1;x+y+k<=n;k++)for(int c=0;c<3;c++)
    printf("-%d -%d -%d 0\n",v(x,y,c),v(x+k,y,c),v(x,y+k,c));
  printf("%d 0\n",v(0,0,0));
}
