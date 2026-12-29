#include <stdint.h>
#include <stdio.h>
float c_add(float a, float b){return a+b;}
double c_mix(float a,double b,int8_t c,uint32_t d,float e){return a+b+c+d+e;}
int8_t c_i8(int x){return (int8_t)x;}
uint16_t c_u16(int x){return (uint16_t)x;}
uint32_t c_u32(int64_t x){return (uint32_t)x;}
int16_t c_i16(int x){return (int16_t)x;}
void c_fill(float*p,int n){for(int i=0;i<n;i++)p[i]=i+0.1f;}
int c_sum(const int32_t*p,int64_t n){int s=0;for(int64_t i=0;i<n;i++)s+=p[i];return s;}
float c_cb(float(*f)(float,int8_t),float x){return f(x,(int8_t)-3);}
uint32_t c_cb2(uint32_t(*f)(uint32_t,int16_t),uint32_t x){return f(x,-1);}
float c_ten(float a,float b,float c,float d,float e,float f,float g,float h,int i1,int i2,int i3,int i4,int i5,int i6,short i7,signed char i8){return a+b*2+c*3+d*4+e*5+f*6+g*7+h*8+i1+i2+i3+i4+i5+i6+i7*100+i8*1000;}
